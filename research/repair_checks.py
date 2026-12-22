"""Study 032. Blind predictions, continuous shift control and metric obstruction."""

import argparse
import tomllib
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas import lab, repair
from physics_cas.lean import verify
from physics_cas.repair_models import check
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
CASES = ("orbits", "broken", "blind", "doublets")


def spec(name):
    return tomllib.loads((ROOT / "examples/repair" / f"{name}.toml").read_text())


def reveal(data, names):
    return [
        f"{g['name']}.{v[0]}={v[-2]}"
        for g in data["series"]
        if g["name"] in names
        for v in g["rows"]
    ]


def continuous(data, power):
    """Sharp endpoints for n^-3 * mu^p / (j+s), s>=0 in this P/D dataset."""
    bands = {Q("1/2"): [], Q("3/2"): []}
    for g in data["series"]:
        low, high = g["rows"]
        n, j, mu, l, dl = map(Q, low[1:])
        nh, jh, muh, h, dh = map(Q, high[1:])
        check(n == nh and jh == j + 1 and mu == muh and g["offset"])
        unit = n**3 / mu**power
        bands[j].append(((h - l - dl - dh) * unit, (h - l + dl + dh) * unit))
    (a, b), (c, d) = [
        (max(x for x, _ in pairs), min(y for _, y in pairs)) for pairs in bands.values()
    ]
    result = {"P": [str(a), str(b)], "D": [str(c), str(d)], "range": None}
    check(min(a, c) > 0 and d / a < 1)
    left, right = max(Q(1, 5), c / b), d / a
    if a <= b and c <= d and left <= right:
        endpoints = []
        for ratio in [left, right]:
            s = (5 * ratio - 1) / (2 * (1 - ratio))
            # Construct one amplitude attaining each endpoint and check it
            # against every original pair, including the withheld ones.
            amplitude = max(a, c / ratio) * (s + Q(1, 2)) * (s + Q(3, 2))
            for j, pairs in bands.items():
                value = amplitude / ((s + j) * (s + j + 1))
                check(all(l <= value <= h for l, h in pairs))
            endpoints.append(str(s))
        result["range"] = endpoints
    return result


def accepted(report):
    return [m["terms"][0] for m in report["models"] if "conflict" not in m["joint"]]


def stress(data):
    results = {}
    for name in (
        "1",
        "17/10",
        "2",
        "A26",
        "A27",
        "A23",
        "HP4",
        "HP2",
        "HD8",
        "HD12",
        "DD8",
        "DD12",
    ):
        t = deepcopy(data)
        t["series"] = [g for g in t["series"] if g["name"] != name]
        for g in t["series"]:
            for row in g["rows"]:
                if name in ("1", "17/10", "2"):
                    row[-1] = str(Q(row[-1]) * Q(name))
                if name in ("A26", "A27") and row[0] == "A29":
                    row[0] = name
                    row[-2:] = ["-1057862", "20"] if name == "A26" else ["-1057845.0", "9.0"]
                if name == "A23" and row[0] == "A12":
                    row[0] = name
                    row[-2:] = ["770649561570.9", "2.0"]
        r = repair.audit(repair.study(t))
        results[name] = {"training": len(r["models"]), "compatible": accepted(r)}
    return results


def controls(reports):
    blind, r = reports["blind"], reports["doublets"]
    check(blind["plan"] == r["plan"])
    chosen = blind["plan"]["selected"]
    check(chosen == "DD8.A15-DD8.A14" and blind["plan"]["options"][chosen]["worst"] == 2)
    check(len(r["library"]) == 510 and len(r["models"]) == 6)
    for before, after in zip(blind["models"], r["models"], strict=True):
        for key in ("training", "coefficients", "ids"):
            check(before[key] == after[key])
        for x, y in zip(before["predictions"], after["predictions"], strict=True):
            check(x["range"] == y["range"] and x["frozen"] == y["frozen"])
    data = spec("doublets")
    one = repair.audit(repair.observe(blind, reveal(data, ["DD8"])))
    check(accepted(one) == accepted(r) == ["n^(-3)*(j+1/2)^(-1)*mu"])
    check(repair.observe(one, reveal(data, ["HD12", "DD12"])) == r)
    check([m["hits"] for m in r["models"]] == [2, 2, 2, 3, 2, 2])
    checks = stress(data)
    powers = range(-2, 4)
    shifts = {str(k): continuous(data, k) for k in powers}
    check([k for k in powers if shifts[str(k)]["range"]] == [0, 1, 2])
    check(len(checks["17/10"]["compatible"]) == 3)
    metric = {}
    for name in ("orbits", "broken"):
        item = reports[name]
        (model,) = item["models"]
        check(len(item["forced"]) == 3 and model["hits"] == 6 and item["minimum"] == 3)
        check(item["metric"]["compatible"] == (name == "orbits"))
        check(item["metric"]["defect"] == ("0" if name == "orbits" else "Q**2*u**3"))
        # Retain only timelike observations. The inferred response cannot change.
        shadow = deepcopy(item["input"])
        shadow["series"] = shadow["series"][:1]
        check(repair.study(shadow, ["u", "b"])["metric"] == item["metric"])
        smaller = repair.audit(repair.study(shadow | {"max_terms": 2}))
        check(smaller["minimum"] is None)
        metric[name] = {
            "required": model["terms"],
            "light_hits": model["hits"],
            "two_terms_ruled_out": True,
        }
    return {
        "stress": checks,
        "continuous_shift": shifts,
        "selected_only": accepted(one),
        "unchanged_before_reveal": True,
        "metric": metric,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    out = args.output
    reports = {}
    for name in CASES:
        r = repair.study(spec(name), ["u", "b"] if name in ("orbits", "broken") else None)
        reports[name] = repair.audit(r)
        proof = repair.certificate(r)
        if args.verify:
            verify(proof, theorem=THEOREM, also=repair.LEMMAS)
        lab.write_file(out / f"{name}.json", lab.encode(r))
        lab.write_file(out / f"{name}.lean", proof)
        print(name, flush=True)
    text = repair.export(reports["orbits"])
    model = lab.experiment(tomllib.loads(text))
    search = model.report["search"]
    check(model.report["status"] == "SYMBOLIC" and search["functional_rank"] == 1)
    # Parse only the local expression generated by the symbolic solver.
    u, w, m, q, b = sp.symbols("u w M Q b")
    (invariant,) = search["invariants"]
    from physics_cas.expressions import Expressions

    value = Expressions((u, w, m, q, b)).parse(invariant)
    check(sp.expand(value + b - w**2 - (b + u**2) * (1 - 2 * m * u + q**2 * u**2)) == 0)
    proof = model.certificate()
    if args.verify:
        verify(proof)
    lab.write_file(out / "flow.toml", text)
    lab.write_file(out / "flow.lean", proof)
    lab.write_file(out / "flow.json", lab.encode(model.report))
    lab.write_file(out / "controls.json", lab.encode(controls(reports)))
    if args.verify:
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
