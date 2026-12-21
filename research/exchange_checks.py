"""Independent vertex calculation, structural controls and replay for study 015."""

import argparse
import tomllib
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

from physics_cas import exchange
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

EXAMPLES = Path(__file__).resolve().parents[1] / "examples" / "exchange"


def sample(name):
    return tomllib.loads((EXAMPLES / f"{name}.toml").read_text(encoding="utf-8"))


def require(ok):
    if not ok:
        raise ArithmeticError("Контрольная проверка не прошла")


def vertices(r):
    """In Earth coordinates, at fixed r, intersect every pair of boundary lines."""
    strips = [
        (F("-3.30"), F("-1.90"), F("-9.1"), F("6.1")),
        (F("-7.12"), F("-1.546"), F(-330), F(390)),
        (r * F("-5.13"), r * F("-0.986"), F(-210), F(210)),
    ]
    lines = [(a, b, c) for a, b, l, h in strips for c in (l, h)]
    for (a, b, c), (d, e, f) in combinations(lines, 2):
        det = a * e - b * d
        if det:
            x, y = (c * e - f * b) / det, (a * f - c * d) / det
            if all(lo <= u * x + v * y <= hi for u, v, lo, hi in strips):
                yield x, y


def crossed(width):
    data = sample("crossed")
    for key, item in data["observations"].items():
        center = int(key in ("ax", "by"))
        item["band"] = [str(center - width), str(center + width)]
    return data


def extended():
    data = sample("solar")
    data.pop("models")
    data["channels"].append("extra")
    data["observations"]["be_al"]["fall"]["extra"] = "1/1000"
    return data


def controls(solar):
    forecast = solar["forecasts"]
    quark = [(y - F("0.986") * x) / F("5.13") for y in (-210, 210) for x in (-8000, 36000)]
    lo, hi = min(quark), max(quark)
    require([str(lo), str(hi)] == forecast["quark"]["local"]["bounds"])
    grid = {}
    for r in (F(3, 4), F(1), F(5, 4)):
        points = list(vertices(r))
        earth = [-y for x, y in points]
        sun = [r * y for y in earth]
        q = [-r * x for x, y in points]
        require(min(sun) >= -8000 and max(sun) <= 36000)
        grid[str(r)] = {
            key: [str(min(v)), str(max(v))]
            for key, v in (("earth_em", earth), ("optical", sun), ("quark", q))
        }
    # Earth strips contain zero. Enlarging r only expands their image in Sun
    # coordinates. Conversely the solar strip in Earth coordinates gets smaller.
    for key in forecast:
        extreme = "3/4" if key == "earth_em" else "5/4"
        require(grid[extreme][key] == forecast[key]["linked"]["bounds"])
    a, b = map(F, grid["5/4"]["optical"])
    gain = F("-6.95") * F("1.65e-10") * F("1e-12")
    models = solar["models"]
    require(models["direct"]["predictions"] == models["transformed"]["predictions"])
    require(models["direct"]["outside_bands"] == [])
    require(models["steeper"]["outside_bands"] == ["ti_pt"])
    require(all(m["outside_ratios"] == [] for m in models.values()))
    controls = {}
    for width in (F(0), F(2, 5), F(499, 1000), F(1, 2), F(501, 1000), F(1)):
        result = exchange.experiment(crossed(width)).report
        require(all(row["feasible"] for row in result["independent"].values()))
        require(result["shared"]["feasible"] == (width >= F(1, 2)))
        controls[str(width)] = result["shared"]["feasible"]
    extra = exchange.experiment(extended()).report
    require(not extra["independent"]["Sun"]["relations"])
    # The two clocks still span the plane accessible on Earth.
    remaining = extra["shared"]["relations"]
    require(len(remaining) == 1)
    require({y for _, y, _ in remaining[0]["products"]} == {"k_alpha", "k_q"})
    require(extra["forecasts"]["quark"]["local"]["bounds"] == [None, None])
    # Withhold both clock inputs. Changing either must not affect the optical forecast.
    perturbed = deepcopy(solar["input"])
    for key in ("k_alpha", "k_q"):
        perturbed["observations"][key]["band"] = ["1", "1"]
    changed = exchange.experiment(perturbed).report
    require(changed["forecasts"]["optical"] == forecast["optical"])
    return {
        "fixed_ratio_vertices": grid,
        "clock_amplitude": [str(gain * b), str(gain * a)],
        "quark_local_width_ratio": str(F(9200000) / (hi - lo)),
        "quark_with_extra_channel": extra["forecasts"]["quark"]["local"],
        "crossed_feasible": controls,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    for name in ("solar", "crossed", "extended"):
        data = extended() if name == "extended" else sample(name)
        run = exchange.experiment(data)
        if name == "solar":
            write_file(args.output / "controls.json", encode(controls(run.report)))
        saved = args.output / f"{name}.json"
        write_file(saved, encode(run.report))
        source = run.certificate()
        require(exchange.replay(saved).certificate() == source)
        if args.verify:
            verify(source, theorem=THEOREM)
        write_file(args.output / f"{name}.lean", source)
        print(name, "shared", run.report["shared"]["feasible"])
    if args.verify:
        verify(
            (EXAMPLES / "Bridge.lean").read_text(),
            theorem="Exchange.threshold",
            also=("Exchange.chart", "Exchange.normalization", "Exchange.invariant"),
        )
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
