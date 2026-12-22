"""Study 016. Rebuild all examples, including counterfactual measurements."""

import argparse
import tomllib
from fractions import Fraction as F
from itertools import product
from pathlib import Path

from physics_cas import exchange
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/matter"
CASES = ("solar", "design", "alloys", "four", "two", "impossible")


def sample(name):
    return tomllib.loads((EXAMPLES / f"{name}.toml").read_text(encoding="utf-8"))


def optical(value):
    data = sample("solar")
    data.pop("forecasts")
    data["observations"]["hypothetical"] = {
        "source": "Sun",
        "clock": {"alpha": "1"},
        "band": [str(value - 50), str(value + 50)],
    }
    return data


def experiment(name):
    if name == "four":
        data = sample("alloys")
        data["channels"].extend(["delta", "electron"])
        return data
    if name in ("two", "impossible"):
        return optical(450 if name == "two" else 800)
    return sample(name)


def require(condition):
    if not condition:
        raise ArithmeticError("Не прошёл контроль исследования 016")


def limits(report):
    """Determine the two suprema by an independent 2D elimination.

    If h·p_sun is negative, one field requires a larger parallel Earth
    response. If it is positive, the Earth response may be zero.
    """
    h, k = F("-0.0356"), F("-0.001332")
    vertices = []
    for t, b in product((F("-9.1"), F("6.1")), (-330, 390)):
        a, c, d, e = map(F, ("-3.30", "-1.90", "-7.12", "-1.546"))
        det = a * e - c * d
        vertices.append(((t * e - c * b) / det, (a * b - t * d) / det))
    smallest = min(h * x + k * y for x, y in vertices)
    slope = -h / F("5.13")
    cost = slope * F("0.986") + k
    one = 210 * slope / cost
    several = (210 * slope - smallest) / cost
    require(max(-y for x, y in vertices) < one < several)
    result = report["forecasts"]["optical"]["composition"]
    for name, cap in (("single", one), ("any", several)):
        require(
            result[name]
            == [
                {
                    "lower": {"value": None, "included": False},
                    "upper": {"value": str(cap), "included": False},
                }
            ]
        )
    return {"one": str(one), "many": str(several), "min_earth": str(smallest)}


def verify_modes(report):
    """Compute original readouts from the synthetic modes with Fraction."""
    design = report["design"]
    if not design["winners"]:
        return
    demo = design["synthetic"]
    model = demo["fit"]["solution"]
    require(len(model["modes"]) == 2)

    def inner(x, y):
        return sum(F(a) * F(b) for a, b in zip(x, y, strict=True))

    probes = report["input"]["observations"]
    for name, obs in {**probes, demo["probe"]: report["input"]["forecasts"][demo["probe"]]}.items():
        charge = report["source_charges"][obs["source"]]
        row = report["rows"].get(name) or report["forecasts"][name]["row"]
        predicted = sum(
            inner(row, m["axis"])
            * (inner(charge, m["axis"]) + F(m["universal"]))
            / F(m["denominator"])
            for m in model["modes"]
        )
        if name in probes:
            lo, hi = map(F, obs["band"])
            require(lo <= predicted <= hi)
        else:
            require(predicted == F(demo["true"]))


def controls(runs):
    thresholds = limits(runs["solar"])
    counts = {}
    for value, expected in [(0, 0), (200, 1), (450, 2), (800, None)]:
        data = exchange.experiment(optical(value)).report
        require(data["shared"]["feasible"] and data["composition"]["minimum"] == expected)
        counts[str(value)] = expected
    for name in ("design", "alloys", "four"):
        report = runs[name]
        verify_modes(report)
        require(report["design"]["winners"] == ["earth_be_al" if name == "four" else "earth_be_ti"])
        for key, entry in report["design"]["probes"].items():
            # In this study all single-mode ranges are one interval and the
            # specified planning window fits inside or clips the larger interval.
            forecast = report["forecasts"][key]["composition"]

            def span(entries):
                (interval,) = entries
                lo = interval["lower"]["value"]
                hi = interval["upper"]["value"]
                return F(lo) if lo else None, F(hi) if hi else None

            a, b = span(forecast["any"])
            c, d = span(forecast["single"])
            lower = max(-1200, a if a is not None else -1200)
            upper = min(1200, b if b is not None else 1200)
            gap = max(0, c - lower if c is not None else 0, upper - d if d is not None else 0)
            require(F(entry["critical_scale"]) == gap / (2 * F(entry["error"])))
    require(
        runs["four"]["invisible_shifts"]
        == [{"axis": ["0", "0", "11", "68"], "universal": "-187/10000"}]
    )
    # Repeat the four-channel calculation without using either clock estimate.
    data = experiment("four")
    for key in ("k_alpha", "k_q"):
        data["observations"].pop(key)
    no_clock = exchange.experiment(data).report
    require(no_clock["design"]["winners"] == ["earth_be_al"])
    require(
        no_clock["forecasts"]["solar_optical"]["composition"]["single"]
        == [
            {
                "lower": {"value": None, "included": False},
                "upper": {"value": None, "included": False},
            }
        ]
    )
    wider = experiment("design")
    wider["design"]["earth_be_ti"]["error"] = "11"
    changed = exchange.experiment(wider).report["design"]
    require(changed["winners"] == ["solar_ti_pt"])
    return {
        "limits": thresholds,
        "minimum_for_synthetic_bands": counts,
        "earth_be_ti_error_11": changed["winners"],
        "four_without_clocks": no_clock["design"]["probes"],
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    runs = {}
    for name in CASES:
        run = exchange.experiment(experiment(name))
        runs[name] = run.report
        saved = args.output / f"{name}.json"
        write_file(saved, encode(run.report))
        source = run.certificate()
        require(exchange.replay(saved).certificate() == source)
        if args.verify:
            verify(source, theorem=THEOREM)
        write_file(args.output / f"{name}.lean", source)
        print(name, run.report["composition"]["minimum"], flush=True)
    write_file(args.output / "controls.json", encode(controls(runs)))
    if args.verify:
        verify(
            (EXAMPLES / "Bounds.lean").read_text(),
            theorem="Matter.many",
            also=("Matter.single", "Matter.contrast", "Matter.invariant"),
        )
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
