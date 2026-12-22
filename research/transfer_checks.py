"""Study 023. Check shell integrals and recover the filter by interpolation."""

import argparse
import json
import tomllib
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, pairwise
from pathlib import Path

from mpmath import mp

from physics_cas import exchange
from physics_cas.lab import encode, write_file
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM
from research.mixtures_checks import inside, val

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/transfer"
LEMMAS = tuple("Transfer." + s for s in ("identity", "noisy", "bound", "incompatible"))


def experiment():
    return tomllib.loads((EXAMPLES / "chen.toml").read_text())


def check(ok):
    if not ok:
        raise ArithmeticError("Не прошла независимая проверка исследования 023")


def response(device, length, gap, channel, *, force, flat=False):
    # Independent shell subtraction using the primitive at each boundary.
    r = val(device["radius_nm"])
    n = {"Au": "118/197", "Cr": "28/52", "Si": "1/2", "Sapphire": "52/102"}

    def shell(z):
        a = r - z
        return (
            (a - length) * mp.exp(-z / length) + (a + length) * mp.exp(-(2 * r - z) / length)
        ) / r

    def layer_sum(key):
        z = mp.mpf(0)
        terms = []
        for i, (h, density, body) in enumerate(device[key]):
            end = z + val(h)
            count = val(n[body])
            charge = (
                channel(count) if callable(channel) else count / 3 if channel == "vector" else 1
            )
            weight = val(density) * charge
            if key == "sphere" and not flat:
                diff = shell(z) - shell(end)
            else:
                bottom = (
                    0 if key == "sphere" and i + 1 == len(device[key]) else mp.exp(-end / length)
                )
                diff = mp.exp(-z / length) - bottom
            terms.append(weight * diff)
            z = end
        return mp.fsum(terms)

    plate = layer_sum("plate")
    if "reference" in device:
        plate -= layer_sum("reference")
    length_si = length * mp.mpf("1e-9")
    pressure = (
        2
        * mp.pi
        * mp.mpf("6.67430e-11")
        * length_si**2
        * mp.exp(-gap / length)
        * layer_sum("sphere")
        * plate
    )
    return pressure * (2 * mp.pi * length_si * r * mp.mpf("1e-9") * 10**15 if force else 1000)


def digits(x):
    return mp.nstr(x, 16)


def validate(result, data, degree, transfer, lower):
    """Solve for the monic filter by imposing the nuisance conditions."""
    rows = [tuple(map(val, row)) for row in data["samples"]]
    points = {x: (y, sd) for x, y, sd in rows}
    spread, pad, gain = map(val, (data["spread"], data["padding_fN"], data["min_abs_gain"]))
    estimates, padding = [], []
    length = degree + 4
    grids = [
        xs
        for xs in combinations(points, length)
        if all(b - a == xs[1] - xs[0] for a, b in pairwise(xs))
    ]
    for grid, trial in zip(grids, result["trials"], strict=True):
        check(list(map(val, trial["positions"])) == list(grid))
        eq = [[mp.exp(-x / l) for x in grid] for l in (30, 500)]
        eq += [[x**power for x in grid] for power in range(degree + 1)]
        coeff = list(
            mp.lu_solve(mp.matrix([r[:-1] for r in eq]), mp.matrix([-r[-1] for r in eq]))
        ) + [1]
        for c, box in zip(coeff, trial["coefficients"], strict=True):
            inside(c, box)

        def total(fn, grid=grid, coeff=coeff):
            return mp.fsum(fn(x, c) for x, c in zip(grid, coeff, strict=True))

        sensitivity = total(lambda x, c, start=grid[0]: c * mp.exp(-(x - start) / 150))
        center = total(lambda x, c: c * points[x][0])
        noise = total(lambda x, c: abs(c) * (spread * points[x][1] + pad))
        local = (abs(center) + noise) / abs(sensitivity)
        factor = mp.exp((grid[0] - rows[0][0]) / 150)
        bound = local * factor
        for key, value in zip(
            ("response", "center", "noise", "local", "at_start"),
            (sensitivity, center, noise, local, bound),
            strict=True,
        ):
            inside(value, trial[key])
        estimates.append(bound)
        padding.append(
            pad
            + (gain * transfer * lower * abs(sensitivity) / factor - noise - abs(center))
            / mp.fsum(map(abs, coeff))
        )
    best = min(estimates)
    check(estimates.index(best) == result["choice"])
    inside(best, result["amplitude_ceiling_fN"])
    inside(best / (lower * transfer), result["gain_ceiling"])
    inside(best / (gain * transfer), result["vector_ceiling_mPa"])
    check(result["incompatible"] == (best < lower * gain * transfer))
    return {
        "degree": degree,
        "trials": len(grids),
        "cap_fN": digits(best),
        "gain_ceiling": digits(best / (lower * transfer)),
        "padding_needed_fN": digits(max(0, max(padding))),
    }


def controls(report):
    data = report["input"]
    previous = json.loads((ROOT / "reports/mixtures/finite.json").read_text())
    out = report["transfer"]
    check(data["mixtures"] == previous["input"]["mixtures"])
    for key, value in out["inverse"].items():
        check(value == previous["mixtures"]["threshold"][key])
    spec = data["transfer"]
    train, test = spec["calibration"], spec["test"]
    values = out["inverse"]["construction"]
    lower = val(out["inverse"]["claim"]["strict_lower"])
    weights = {val(1 / Fraction(m["rate"])): val(m["weight"]) for m in values["modes"]}
    weights[150] = -val(values["vector"])
    signals = {}
    for p in out["poles"]:
        l = val(p["range_nm"])
        key = p["kind"]
        a = response(train, l, 162, key, force=False)
        b = response(test, l, 200, key, force=True)
        eta = abs(weights[l]) / a
        signals[l] = weights[l] * b / a
        check(val(p["signed_mPa"]) == weights[l])
        for field, num in (
            ("pressure_per_unit", a),
            ("force_per_unit", b),
            ("strength", eta),
            ("transfer_fN_per_mPa", b / a),
            ("signed_fN", signals[l]),
        ):
            inside(num, p[field])
        if key == "vector":
            transfer = b / a
            planar = response(test, l, 200, key, force=True, flat=True) / a
    claim = out["filter"]["lean"]
    check(transfer >= val(claim["transfer_floor"]))
    check(
        val(claim["cap_fN"])
        < val(claim["strict_gain_ceiling"]) * val(claim["transfer_floor"]) * lower
    )
    for row, summary in zip(data["mixtures"]["samples"], out["calibration"], strict=True):
        x, y, e = map(val, row)
        fit = val(values["offset"]) + mp.fsum(
            w * mp.exp(-(x - 162) / l) for l, w in weights.items()
        )
        inside(fit, summary["mPa"])
        check(abs(fit - y) <= e)
    pairs = []
    for row, summary in zip(test["samples"], out["predictions"], strict=True):
        x, y, sd = map(val, row)
        prediction = mp.fsum(w * mp.exp(-(x - 200) / l) for l, w in signals.items())
        inside(prediction, summary["fN"])
        pairs.append((prediction, y, sd * val(test["spread"]) + val(test["padding_fN"])))
    fixed = min(
        (abs(a - b) + e + f) / abs(x - y) for (x, a, e), (y, b, f) in combinations(pairs, 2)
    )
    inside(fixed, out["fixed"]["gain_ceiling"])
    drifts = []
    for degree in range(3):
        trial = deepcopy(data)
        trial["transfer"]["test"]["drift_degree"] = degree
        filt = (
            out["filter"]
            if degree == 0
            else exchange.experiment(trial).report["transfer"]["filter"]
        )
        drifts.append(validate(filt, test, degree, transfer, lower))
    return {
        "nominal_fN_per_mPa": digits(transfer),
        "planar_test_fN_per_mPa": digits(planar),
        "fixed_gain_ceiling": digits(fixed),
        "at_200_fN": digits(pairs[0][0]),
        "backgrounds": drifts,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    run = exchange.experiment(experiment())
    proof = run.certificate()
    path = args.output / "chen.json"
    write_file(path, encode(run.report))
    check(exchange.replay(path).certificate() == proof)
    with mp.workdps(100):
        checked = controls(run.report)
    write_file(args.output / "controls.json", encode(checked))
    write_file(args.output / "chen.lean", proof)
    if args.verify:
        verify(
            proof + "".join(f"#print axioms {n}\n" for n in LEMMAS), theorem=THEOREM, also=LEMMAS
        )
        print("LEAN_VERIFIED")


if __name__ == "__main__":
    main()
