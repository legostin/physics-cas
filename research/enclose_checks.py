"""Study 039. Independent forward replay and high-precision distance controls."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

import mpmath as mp

from physics_cas import enclose, lab
from physics_cas.drive_models import action, check
from physics_cas.enclose_lean import LEMMAS, certificate
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .drive_inputs import excite
from .enclose_inputs import BAO, cosmology, rebuild

LEAN = ("joint", "alternative", "desi", "noisy")


def fields(reports):
    raw = reports["noisy"]
    for name in ("noisy", "gaps", "wide"):
        r = reports[name]
        check("models" not in r["input"] and r["classes"]["visible"]["status"] == "excluded")
        fs = r["classes"]["families"]
        check(
            len(fs) == 2
            and r["plan"]["status"] == ("unresolved" if name == "wide" else "guaranteed")
        )
        for f in fs:
            w = f["witness"]
            m = action(w["model"], 2)
            k = Q(m.stiffness[2, 2])
            lo, hi = map(Q, f["ranges"]["k"])
            check(lo <= k <= hi and Q(f["ranges"]["G12"][0]) > 0)
            fit = w["fit"]["shared"]
            pulse = list(map(Q, fit["point"]))
            pulse[0] += 1
            simulated = excite(m, r["input"], pulse)
            error = max(
                abs(Q(a) - Q(b))
                for dev, table in simulated.items()
                for row, observed in zip(table, r["input"]["data"][dev], strict=True)
                for a, b in zip(row, observed, strict=True)
                if b != "?"
            )
            check(error == Q(fit["distance"]) <= Q(r["input"]["error"]))
    opened = reports["opened"]
    check(enclose.observe(raw, opened["input"]["opened"]) == opened)
    check(raw["plan"]["selected"] == "pushG")
    check([r["status"] for r in opened["test"]["results"].values()] == ["excluded", "witness"])
    missing = enclose.observe(
        raw, {k: v for k, v in opened["input"]["opened"].items() if k != "monitor"}
    )
    check([r["status"] for r in missing["test"]["results"].values()] == ["unresolved", "witness"])
    return missing["test"]


def distance_check(result):
    # Independent quadrature at both ends, separate from directed midpoint bounds.
    r = result["bracket"]
    check(r["status"] == "bracketed")
    rows = result["input"]["distances"]

    def value(x):
        y = Q(x)
        return mp.mpf(y.numerator) / y.denominator

    checks = []
    with mp.workdps(42):
        for kind in ("lower", "upper"):
            for t in r[kind]["trials"]:
                if "first" not in t or (kind == "upper" and t["status"] != "witness"):
                    continue
                a, b = map(value, t["coefficients"])
                i, j = t["powers"]

                def radial(x, a=a, b=b, i=i, j=j):
                    return 100 / mp.sqrt(a * (1 + x) ** i + b * (1 + x) ** j)

                vals = []
                for row, interval in zip(rows, t.get("distances", [t["first"]])):
                    z, m, e, v, h = map(value, row)
                    x = mp.quad(radial, [0, z])
                    lo, hi = map(value, interval)
                    check(lo <= x <= hi)
                    f = value(t["factor"])
                    if kind == "upper":
                        check(abs(x - m) <= f * e and abs(radial(z) - v) <= f * h + mp.mpf("1e-36"))
                    else:
                        check(x < m - f * e)
                    vals.append(mp.nstr(x, 18))
                checks.append({"endpoint": kind, "powers": [i, j], "distances": vals})
    return checks


def validate(reports):
    missing = fields(reports)
    radial = reports["desi"]
    check(len(radial["trials"]) == 15 and radial["feasible"] == [11] and not radial["unresolved"])
    check(radial["trials"][11]["names"] == ["p1", "p4"])
    check(
        [
            r["powers"]
            for r in reports["joint"]["bracket"]["upper"]["trials"]
            if r["status"] == "witness"
        ]
        == [[0, 3]]
    )
    checks = {}
    for name, lo in [("joint", 144801), ("alternative", 197841)]:
        b = reports[name]["bracket"]
        check(
            Q(b["lower"]["factor"]) == Q(lo, 100000)
            and Q(b["upper"]["factor"]) == Q(lo + 1, 100000)
        )
        checks[name] = distance_check(reports[name])
    omit = {}
    for row in BAO.splitlines():
        key = row.split()[0]
        test = enclose.study(cosmology(omit=key))
        omit[key] = [test["trials"][i]["names"] for i in test["feasible"]]
    return {"without_monitor": missing, "quadrature": checks, "radial_leave_one_out": omit}


def main(out, lean):
    results = {}
    for name, spec in rebuild().items():
        path = out / (name + ".json")
        lab.write_file(path, lab.encode(enclose.study(spec)))
        results[name] = enclose.audit(enclose.replay(path))
    lab.write_file(out / "controls.json", lab.encode(validate(results)))
    for name in LEAN:
        text = certificate(results[name])
        if lean:
            print("LEAN_VERIFIED", name, verify(text, theorem=THEOREM, also=LEMMAS), flush=True)
        lab.write_file(out / (name + ".lean"), text)
    print("ENCLOSE_CHECKS_OK")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("out", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    main(a.out, a.verify)
