"""Study 033. Exact detection limits, calibration sensitivity, lunar controls."""

import argparse
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, repair, resolve
from physics_cas.lean import verify
from physics_cas.resolve_models import check
from physics_cas.synthesis_lean import THEOREM

from .resolve_inputs import shell_check, spec

CASES = ("shell", "pair", "drift", "calibrated", "lunar", "mismatch", "orbits", "broken")
PAIR = ["low=0.0944", "wide=0.2744"]


def field(r, name="composition"):
    return r["effects"][name]


def controls(cases):
    r = cases["shell"]
    design = field(r)["design"]
    check(design["selected"] == ["low", "wide"] and design["hidden"] == "551/162000")
    check(design["structure"]["rank"] == 4 and r["structure"]["rank"] == 2)
    future = shell_check()
    check(future["low"] == Q("0.0944") and future["wide"] == Q("0.2744"))
    singles = {}
    for label, value in future.items():
        s = deepcopy(r["input"])
        s["probes"] = [p for p in s["probes"] if p[0] == label]
        opened = resolve.audit(resolve.observe({"input": s}, [f"{label}={value}"]))
        check(field(opened)["null"] is not None)
        singles[label] = field(opened)["prior"]["range"]
    observed = field(cases["pair"])
    l, h = map(Q, observed["prior"]["range"])
    check(0 < l < Q(1, 80) < h)
    check(field(cases["pair"], "reference")["null"] is not None)
    check(field(cases["pair"], "reciprocal")["null"] is not None)
    # Recompute the four-row identity directly, without the optimizer.
    f = cases["pair"]["structure"]["numerators"]["composition"]
    check(Q(f["center"]) == Q(1, 125) and Q(f["error"]) == Q(551, 648000))
    check(f["weights"] == {"a": "25/2", "b": "-100/9", "low": "-725/162", "wide": "250/81"})
    # A common mass factor for both species, changing only the B reading.
    uniform = deepcopy(cases["pair"]["input"])
    uniform["data"][1][-2] = "0.0868"
    same = resolve.audit(resolve.study(uniform))
    check(field(same)["null"] is not None)
    # Remove restrictive parameter bounds and retain only a broad positivity box.
    loose = deepcopy(cases["pair"]["input"])
    loose["probes"] = []
    loose["shell"]["box"] = ["1/10", "10"]
    wide = resolve.audit(resolve.study(loose))
    check(field(wide)["prior"]["range"] == observed["prior"]["range"])
    drift = cases["drift"]
    short = resolve.audit(resolve.study(drift["input"] | {"budget": 2}))
    before = resolve.audit(resolve.observe(short, PAIR))
    check(field(before)["null"] is not None and field(cases["calibrated"])["null"] is None)
    check(field(short)["design"]["selected"] == ["low", "wide"])
    check(field(drift)["design"]["selected"] == ["low", "wide", "calibration"])
    check("composition" not in short["effects"]["composition"]["design"]["structure"]["numerators"])
    # Check the lunar algebra analytically at all eight corners.
    lunar = cases["lunar"]
    e = field(lunar, "nonlinearity")
    check(e["design"]["selected"] == ["range", "balance"])
    check(e["contrast"][0]["weights"] == {"uw": "50/89", "llr": "-50/89", "cassini": "1/4"})
    check(e["prior"]["range"] == ["-4389/17800", "15229/8900"])
    check(e["design"]["hidden"] == "5327/17800")
    check(field(cases["mismatch"], "nonlinearity")["prior"]["range"] is None)
    check(field(cases["mismatch"], "nonlinearity")["design"]["hidden"] is None)
    limits = {}
    for name, measurement in (("historical", ["-1", "1.4"]), ("infrared", ["-0.21", "0.24"])):
        for width in ["0", "1/4", "1"]:
            s = spec("mismatch")
            s["data"][0][-2:] = measurement
            s["probes"] = []
            s["data"].append(["transfer", "offset", [], "0", width])
            result = resolve.audit(resolve.study(s))
            center, error = map(Q, measurement)
            vals = [
                Q(50, 89) * (w - x + z) + g / 4
                for w in [Q("-0.4"), Q("2.4")]
                for x in (center - error, center + error)
                for z in (-Q(width), Q(width))
                for g in (Q("-0.02"), Q("0.44"))
            ]
            check(
                field(result, "nonlinearity")["prior"]["range"] == [str(min(vals)), str(max(vals))]
            )
            limits[f"{name}_{width}"] = [str(min(vals)), str(max(vals))]
    return {
        "singles": singles,
        "same_mass": field(same)["prior"]["range"],
        "wide_box": field(wide)["prior"]["range"],
        "uncalibrated": field(before)["prior"]["range"],
        "uncalibrated_limit": field(short)["design"]["hidden"],
        "lunar": limits,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    out = args.output
    cases = {}
    for name in CASES:
        if name in ("orbits", "broken"):
            before = repair.audit(repair.study(spec(name)))
            check(len(before["models"]) == 1 and before["minimum"] == 3)
            inputs = resolve.transfer(before, ["u", "b"])
            r = resolve.study(inputs)
            check(set(inputs["effects"].values()) == {"-2*c0 + c2", "c1 - 3"})
            check(("conflict" in r["joint"]) == (name == "broken"))
        elif name == "pair":
            r = resolve.observe(cases["shell"], PAIR)
        elif name == "calibrated":
            r = resolve.observe(cases["drift"], PAIR + ["calibration=0"])
        else:
            r = resolve.study(spec(name))
        cases[name] = resolve.audit(r)
        source = resolve.certificate(r)
        if args.verify:
            verify(source, theorem=THEOREM, also=resolve.LEMMAS)
        lab.write_file(out / f"{name}.json", lab.encode(r))
        lab.write_file(out / f"{name}.lean", source)
        print(name, flush=True)
    lab.write_file(out / "controls.json", lab.encode(controls(cases)))
    if args.verify:
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
