"""Study 035. Transfer tests, false positives, and kinematic consistency."""

import argparse
import tomllib
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas import lab, profile, transport
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM
from physics_cas.transport_models import TIME, check, read
from physics_cas.transport_moments import analyze

from .transport_inputs import EXAMPLES, ROOT, bao, cases, orbits, rebuild

LEAN = ("orbits", "broken", "sharp", "bao")


def projected(s):
    previous = tomllib.loads((ROOT / "examples/profile/scalar.toml").read_text())
    for block in ("data", "tests"):
        by_name = {r[0]: r[3:] for r in s[block]}
        for tag, _, entry, *_ in previous[block]:
            for row in entry["local"]["data"][:4]:
                row[3:] = by_name[tag + row[0]]
    return profile.study(previous)


def controls(results):
    original = results["orbits"]
    broken = results["broken"]
    check(
        transport.observe(results["hidden"], [r[0] + "=" + r[3] for r in orbits()["tests"]])
        == original
    )
    check(original["minimum"] == 5)
    (m,) = original["models"]
    check(
        m["terms"] == ["k0", "m", "q", "a", "b"] and m["hits"] == 3 and "conflict" not in m["joint"]
    )
    check(all(r["possible"] for r in m["predictions"]))
    (precise,) = results["sharp"]["models"]
    check(precise["training"]["point"] == ["1", "1", "1", "1/12", "-1/6", "1/12"])
    check(precise["terms"] == ["k0", "m", "q", "a", "b", "c"] and precise["hits"] == 4)
    check(sum("conflict" not in m["joint"] for m in results["unscreened"]["models"]) == 2)
    first = projected(original["input"])
    second = projected(broken["input"])
    check(first == profile.replay(ROOT / "reports/profile/scalar.json"))
    check(first["models"] == second["models"] and first["sources"] != second["sources"])
    d = broken["diagnosis"]
    check(not broken["models"] and d["fields"] == ["K"])
    check(Q(d["center"]) == Q(4, 11875) > Q(d["width"]) == Q(251, 14250000))
    # Even without the matter readings, the independently inferred K bands are disjoint.
    lights = {}
    for tag in ("u1", "u5"):
        lo, hi = [
            next(row for row in broken["input"]["data"] if row[0] == tag + s)
            for s in ("low", "wide")
        ]
        center = (Q(hi[3]) - Q(lo[3])) / Q("0.18")
        width = (Q(hi[4]) + Q(lo[4])) / Q("0.18")
        lights[tag] = [str(center - width), str(center + width)]
    check(Q(lights["u1"][1]) < Q(lights["u5"][0]))
    for name, size, count in (
        ("bao", 5, 4),
        ("wide", 3, 1),
        ("transverse", 3, 1),
        ("radial", 3, 4),
    ):
        r = results[name]
        check((r["minimum"], len(r["models"])) == (size, count))
        if name in ("transverse", "radial"):
            check(all("conflict" in m["joint"] for m in r["models"]))
    # The fitted polynomial examples are positive over the observed interval.
    for model in results["bao"]["models"]:
        coeff = dict(zip(model["terms"], map(Q, model["training"]["point"]), strict=True))
        v = sum(x * TIME ** int(k[1:]) for k, x in coeff.items())
        check(v.subs(TIME, 0) > 0 and sp.Poly(v, TIME).count_roots(0, Q("2.33")) == 0)
    kinematics = {}
    for label in ("box", "ellipse"):
        s = bao(ellipse=label == "ellipse")
        a = analyze(s, read(s))
        check(a["positive_witness"] and len(a["reversals"]) == 1)
        chain = [a["tests"][i] for i in a["chain"]]
        check([r["direction"] for r in chain] == [1, -1])
        check([r["direction"] for r in a["rate_only"]] == [-1])
        check(
            chain[0]["interval"] == ["0", "467/500"]
            and chain[1]["interval"] == ["467/500", "233/100"]
        )
        kinematics[label] = chain
    check(results["wide"]["moments"]["reversals"] == results["bao"]["moments"]["reversals"])
    return {
        "projected_profiles_equal": True,
        "independent_light_bands": lights,
        "signs": kinematics,
        "summary": {
            name: {
                "minimum": r["minimum"],
                "models": len(r["models"]),
                "joint": sum("conflict" not in m["joint"] for m in r["models"] if m["joint"])
                if any(m["joint"] for m in r["models"])
                else None,
                "best_scale": r["models"][0]["training"]["scale"] if r["models"] else None,
            }
            for name, r in results.items()
        },
    }


def main(out, lean):
    rebuild()
    results = {}
    for name in cases():
        path = out / (name + ".json")
        result = transport.study(tomllib.loads((EXAMPLES / (name + ".toml")).read_text()))
        lab.write_file(path, lab.encode(result))
        results[name] = transport.audit(transport.replay(path))
        if name in LEAN:
            src = transport.certificate(results[name])
            if lean:
                print(
                    "LEAN_VERIFIED",
                    name,
                    verify(src, theorem=THEOREM, also=transport.LEMMAS),
                    flush=True,
                )
            lab.write_file(out / (name + ".lean"), src)
    lab.write_file(out / "controls.json", lab.encode(controls(results)))
    print("TRANSPORT_CHECKS_OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    main(args.out, args.verify)
