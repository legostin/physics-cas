"""Study 031. Independently replay the discovery, transfer and factor bounds."""

import argparse
import tomllib
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import bridge, lab
from physics_cas.bridge_factor import solve
from physics_cas.bridge_models import check, read
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
CASES = ("orbit", "ambiguity", "resolved", "binary", "lines", "exchange")
FLOWS = ("reduced", "pullback")


def spec(name):
    return tomllib.loads((ROOT / "examples/bridge" / f"{name}.toml").read_text())


def ppb(item):
    # Smallest symmetric relative discrepancy e=(R-1)/(R+1).
    unit = 10**15
    l, h = 0, unit
    d, r = item["degree"], Q(item["ratio"])
    if r == 1:
        return ["0", "0"]
    while h - l > 1:
        x = (l + h) // 2
        if Q(unit + x, unit - x) ** d >= r:
            h = x
        else:
            l = x
    return [str(Q(v, 10**6)) for v in (l, h)]


def expanded(raw, multiplier):
    trial = deepcopy(raw)
    domain = trial["domain"][0]
    for row in domain["train"] + domain["test"]:
        lo, hi = map(Q, row[-1])
        center, radius = (lo + hi) / 2, (hi - lo) * multiplier / 2
        row[-1] = [str(center - radius), str(center + radius)]
    return solve(read(trial))


def controls(reports):
    binary = reports["binary"]
    check(len(binary["laws"]) == 1)
    law = binary["laws"][0]
    check([w["weights"] for w in law["combined"] if w["hits"] == 4] == [[1, 1]])
    check(reports["ambiguity"]["plan"]["selected"] == "electric.both")
    check(len(reports["resolved"]["laws"]) == 1)
    # Change all held-out labels and mixed observations. The training result
    # and the active experiment must stay the same.
    shadow = spec("ambiguity")
    for d in shadow["domain"]:
        for row in d["test"]:
            row[-1] = "777"
    other = bridge.study(shadow)
    check(all(reports["ambiguity"][key] == other[key] for key in ("plan", "best", "profile")))
    lines = reports["lines"]
    check(len(lines["laws"]) == 18 and len(reports["exchange"]["laws"]) == 1)
    symmetric = reports["exchange"]["laws"][0]
    check(symmetric["maps"]["lines"]["exchanges"] == [["m", "M"]])
    check(symmetric["transfer"]["hits"] == 3)
    check(lines["input"] == spec("lines"))
    smaller = bridge.audit(bridge.study(spec("lines") | {"tolerance": "0"}))
    check(not smaller["laws"])
    check(smaller["best"]["error"] == lines["best"]["error"])
    # Combinatorial controls with broader libraries, including extra decoys.
    controls = {}
    for name, changes in [
        ("orbit", {"order": 5, "terms": 2, "coefficient": [0, 0, 0, 0]}),
        ("binary", {"order": 6, "coefficient": [0, 0, 0, 0]}),
        ("lines", {"order": 6}),
        ("exchange", {"order": 6}),
    ]:
        r = bridge.audit(bridge.study(spec(name) | changes))
        controls[name] = {
            "count": len(r["laws"]),
            "best": r["best"],
            "combinations": r["counts"]["combinations"],
        }
    table = spec("lines")
    # At unit width, check the elementary 2 x 2 minor against the result on
    # the whole incomplete table. Neither choice requires a transition model.
    (h, d, t), u = (
        [row[-1] for row in table["domain"][0]["train"]],
        table["domain"][0]["test"][0][-1],
    )
    ratio = Q(u[0]) * Q(h[0]) / (Q(d[1]) * Q(t[1]))
    check(lines["separation"]["degree"] == 2 and ratio == Q(lines["separation"]["ratio"]))
    variants = {}
    for factor in (1, 2, 5, 10, 100, 200, 300):
        item = expanded(table, factor)
        variants[str(factor)] = {
            "cycle": item["cycle"],
            "ppb": ppb(item),
            "ratio": item["ratio"],
            "degree": item["degree"],
        }
    low, high = 1, 1000
    check(expanded(table, high)["ratio"] == "1")
    while high - low > 1:
        m = (low + high) // 2
        if expanded(table, m)["ratio"] == "1":
            high = m
        else:
            low = m
    return {
        "broader": controls,
        "uncertainty": variants,
        "first_integer_multiplier": high,
        "exact_bands_feasible": len(smaller["laws"]),
        "held_out_invariance": True,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    out = args.output
    reports = {}
    for name in CASES:
        r = (
            bridge.observe(reports["ambiguity"], ["electric.both=3"])
            if name == "resolved"
            else bridge.study(spec(name))
        )
        reports[name] = bridge.audit(r)
        proof = bridge.certificate(r)
        if args.verify:
            verify(proof, theorem=THEOREM, also=bridge.LEMMAS)
        lab.write_file(out / f"{name}.json", lab.encode(r))
        lab.write_file(out / f"{name}.lean", proof)
        print(name, flush=True)
    texts = bridge.export(reports["binary"], 0, ["gravity", "electric"])
    for name, source in zip(FLOWS, texts, strict=True):
        model = lab.experiment(tomllib.loads(source))
        check(model.report["status"] == "SYMBOLIC")
        result = model.report["search"]
        check(len(result["invariants"]) == 4 and result["functional_rank"] == 3)
        proof = model.certificate()
        if args.verify:
            verify(proof)
        lab.write_file(out / f"{name}.toml", source)
        lab.write_file(out / f"{name}.json", lab.encode(model.report))
        lab.write_file(out / f"{name}.lean", proof)
        print(name, flush=True)
    lab.write_file(out / "controls.json", lab.encode(controls(reports)))
    if args.verify:
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
