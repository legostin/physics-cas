"""Study 021. Independent linear solves and quadrature on the physical layers."""

import argparse
import tomllib
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from mpmath import mp

from physics_cas import exchange
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

EXAMPLES = Path(__file__).resolve().parents[1] / "examples/layered"
CASES = ("decca", "irregular", "contradiction")
LEMMAS = tuple(
    "Layered." + s
    for s in (
        "identity",
        "gap_pos",
        "decreasing",
        "increasing",
        "rigidity",
        "tail_bound",
        "finite_errors",
        "compatible",
    )
)


def experiment(name):
    if name not in CASES:
        raise ValueError(name)
    return tomllib.loads((EXAMPLES / f"{name}.toml").read_text())


def require(ok):
    if not ok:
        raise ArithmeticError("Не прошёл контроль исследования 021")


def value(x):
    f = Fraction(x)
    return mp.mpf(f.numerator) / f.denominator


def enclosed(interval, x):
    lo, hi = map(value, interval)
    require(lo <= x <= hi)
    require(hi - lo < mp.mpf("1e-12") * max(abs(x), mp.mpf("1e-14")))


def design(report):
    spec, out = report["input"]["layered"], report["layered"]
    data = {value(d): (value(y), value(e)) for d, y, e in spec["readings"]}
    lengths = list(map(value, spec["window_nm"]))
    M = 1 / value(spec["vector_nm"])
    a, *inside, end = list(data)
    trials = []
    for (b, c), trial in zip(combinations(inside, 2), out["trials"], strict=True):
        distances = [a, b, c, end]
        require(list(map(value, trial["nm"])) == distances)
        t = [x - a for x in distances]
        # Set the second coefficient to -1. Annihilate the constant and
        # the exponential and its derivative with respect to inverse range.
        mat = mp.matrix(
            [[1] * 4, [mp.exp(-M * x) for x in t], [x * mp.exp(-M * x) for x in t], [0, 1, 0, 0]]
        )
        coeff = mp.lu_solve(mat, [0, 0, 0, -1])
        for x, interval in zip(coeff, trial["coefficients"], strict=True):
            enclosed(interval, x)
        y = mp.fdot(coeff, [data[x][0] for x in distances])
        if all(data[x][0] == data[a][0] for x in distances):
            require(abs(y) < mp.mpf("1e-55"))
            y = 0  # The first linear equation makes this exactly zero.
        e = mp.fdot([abs(x) for x in coeff], [data[x][1] for x in distances])
        enclosed(trial["center"], y)
        enclosed(trial["noise"], e)
        enclosed(trial["budget"], y + e)
        gaps = []
        for length, interval in zip(reversed(lengths), trial["edge_gaps"], strict=True):
            g = mp.fdot(coeff, [mp.exp(-x / length) for x in t]) / (1 - mp.exp(-t[-1] / length))
            require(g > 0)
            enclosed(interval, g)
            gaps.append(g)
        if y + e < 0:
            require(out["status"] == trial["status"] == "INCONSISTENT")
            require(out["claim"]["kind"] == "CONTRADICTION")
            return {"negative_budget_mPa": mp.nstr(y + e, 15)}
        limit = (y + e) / min(gaps)
        enclosed(trial["upper_drop_mPa"], limit)
        trials.append((limit, trial["nm"]))
    winner = min(trials)
    require(out["unique"] and trials[out["choice"]] == winner)
    require(out["claim"]["kind"] == "NUMERIC")
    require(winner[0] <= value(out["claim"]["upper_drop_mPa"]) < winner[0] + mp.mpf("0.000011"))
    return {
        "count": len(trials),
        "winner_nm": winner[1],
        "bound_mPa": mp.nstr(winner[0], 16),
        "runner_up_mPa": mp.nstr(sorted(trials)[1][0], 16),
    }


def quadrature(report):
    spec = report["input"]["layered"]
    apparatus = spec["apparatus"]
    a, d = (value(spec["readings"][i][0]) for i in (0, -1))
    radius = value(apparatus["radius_nm"])
    out = report["layered"]
    result = []

    def slab(layers, length):
        density, z = 0, 0
        for h, rho in layers:
            end = z + value(h)
            density += value(rho) * mp.quad(lambda x: mp.exp(-x / length), [z, end]) / length
            z = end
        return density

    for probe in out["probes"]:
        length = value(probe["range_nm"])

        # Slice each shell into horizontal annuli. Areas exclude a factor pi.
        def section(z, r):
            return max(0, r * r - (z - radius) ** 2)

        r, integral = radius, 0
        for h, rho in apparatus["sphere"]:
            inner = r - value(h)
            heights = sorted({radius - r, radius - inner, radius, radius + inner, radius + r})
            integral += value(rho) * mp.quad(
                lambda z, r=r, inner=inner, length=length: (
                    (section(z, r) - section(z, inner)) * mp.exp(-z / length)
                ),
                heights,
            )
            r = inner
        curved = integral / (2 * radius * length**2)
        flat = slab(apparatus["sphere"], length)
        plate = slab(apparatus["plate"], length)
        factor = 2 * mp.pi * mp.mpf("6.67430e-11") * (length * mp.mpf("1e-9")) ** 2 * 1000 * plate
        near = factor * curved * mp.exp(-a / length)
        delta = near - factor * curved * mp.exp(-d / length)
        for name, x in [
            ("near_mPa", near),
            ("flat_mPa", factor * flat * mp.exp(-a / length)),
            ("drop_mPa", delta),
            ("sphere_over_flat", curved / flat),
        ]:
            enclosed(probe[name], x)
        row = {
            "range_nm": probe["range_nm"],
            "drop_mPa": mp.nstr(delta, 14),
            "curved_over_flat": mp.nstr(curved / flat, 14),
        }
        if probe["outside"]:
            bounds = out["trials"][out["choice"]]["upper_drop_mPa"]
            middle = (value(bounds[0]) + value(bounds[1])) / 2
            enclosed(probe["upper_alpha"], middle / delta)
            row["alpha_cap"] = mp.nstr(middle / delta, 14)
        else:
            require("upper_alpha" not in probe)
        result.append(row)
    return result


def controls(runs):
    with mp.workdps(65):
        results = {name: design(run) for name, run in runs.items()}
        require(results["decca"]["winner_nm"] == ["162", "400", "550", "746"])
        results["quadrature"] = quadrature(runs["decca"])
        return results


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    runs = {}
    for name in CASES:
        run = exchange.experiment(experiment(name))
        runs[name] = run.report
        path = args.output / f"{name}.json"
        write_file(path, encode(run.report))
        source = run.certificate()
        require(exchange.replay(path).certificate() == source)
        if args.verify:
            verify(
                source + "".join(f"#print axioms {n}\n" for n in LEMMAS),
                theorem=THEOREM,
                also=LEMMAS,
            )
        write_file(args.output / f"{name}.lean", source)
        print(name, flush=True)
    write_file(args.output / "controls.json", encode(controls(runs)))
    if args.verify:
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
