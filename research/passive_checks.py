"""Study 037. Repeat the complete inference and open the held-out samples."""

import argparse
import tomllib
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas import lab, passive
from physics_cas.lean import verify
from physics_cas.passive_models import check
from physics_cas.synthesis_lean import THEOREM

from .passive_inputs import EXAMPLES, STARTS, cases, dense, rebuild, record

LEAN = ("peak", "late", "detectors", "opened")


def opened(r, target):
    vals = [row[0] + "=" + row[-1] for row in target["input"]["tests"]]
    check(passive.observe(r, vals) == target)


def validate(results):
    opened(results["source"], results["opened"])
    opened(results["blind"], results["late"])
    r = results["opened"]
    check(r["rank"]["dimension_at_least"] == 4)
    check(r["rank"]["trials"][-1]["kernel"] == ["81/256", "9/64", "3/4", "1/4", "1"])
    for name in ("separate", "oneway"):
        check(r["models"][name]["training"]["status"] == "excluded")
        check(results["wide"]["models"][name]["joint"]["status"] == "unresolved")
    for name in ("mixed", "relay", "direct"):
        m = r["models"][name]
        check(m["training"]["status"] == m["joint"]["status"] == "compatible")
        check(all(v["overlap"] for v in m["predictions"].values()))
    check(
        {i["target"] for i in r["maps"] if i["covers_box"] and i["source"] == "direct"}
        == {"relay", "mixed"}
    )
    check(not any(i["source"] == "relay" for i in r["maps"]))
    extra = r["lift"]
    k = sp.Matrix(extra["transition"])[:3, :3]
    check(k == k.T and k[0, 1] == 0 and k[0, 2] * k[1, 2] != 0)
    check(set(k.eigenvals()) == {sp.Rational(1, 2), sp.Rational(-3, 4), sp.Rational(-7, 8)})
    check(results["peak"]["rank"]["dimension_at_least"] == 3)
    check(results["detectors"]["rank"]["dimension_at_least"] == 3)
    best = results["late"]["wave"]
    dense_fit = results["dense"]["wave"]
    check(best == dense_fit | {"fine": None})
    check(best["inside"] and all(v["inside"] for v in best["tests"].values()))
    for key, count in [("training", 192), ("future", 64)]:
        d = dense_fit["fine"][key]
        check(d["inside"] and d["count"] == count and Q(d["upper"]) < Q(1, 100))


def sweep():
    data = []
    for start in STARTS:
        for channels in (["NR"], ["H", "L"]):
            f = channels == ["NR"] and 4 <= start <= 8
            s = dense(start) if f else record(channels, start)
            r = passive.study(s)
            rank = r["rank"]
            item = rank["trials"][rank["best"]["2"]]
            wave = r["wave"]
            err = max(abs(Q(test["residual"])) for test in wave["tests"].values())
            data.append(
                {
                    "channels": channels,
                    "tick": start,
                    "shifts": item["shifts"],
                    "lower": item["lower"],
                    "upper": wave["upper"],
                    "forecast": str(err),
                    "parameters": wave["parameters"],
                    "fine": wave["fine"],
                }
            )
    coarse = {d["tick"]: d for d in data if d["channels"] == ["NR"]}
    check(all(Q(coarse[i]["lower"]) > Q(1, 100) for i in range(5)))
    check(Q(coarse[5]["upper"]) < Q(1, 100) < Q(coarse[5]["forecast"]))
    check(all(Q(coarse[i]["forecast"]) < Q(1, 100) for i in STARTS if i >= 6))
    check(all(Q(d["lower"]) > Q(1, 10) for d in data if d["channels"] == ["H", "L"]))
    return data


def main(out, lean):
    rebuild()
    results = {}
    for name in cases():
        spec = tomllib.loads((EXAMPLES / (name + ".toml")).read_text())
        path = out / (name + ".json")
        lab.write_file(path, lab.encode(passive.study(spec)))
        results[name] = passive.audit(passive.replay(path))
        if name in LEAN:
            proof = passive.certificate(results[name])
            if lean:
                print(
                    "LEAN_VERIFIED",
                    name,
                    verify(proof, theorem=THEOREM, also=passive.LEMMAS),
                    flush=True,
                )
            lab.write_file(out / (name + ".lean"), proof)
    validate(results)
    lab.write_file(out / "sweep.json", lab.encode(sweep()))
    print("PASSIVE_CHECKS_OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    main(args.out, args.verify)
