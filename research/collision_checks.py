"""Independent checks of the polynomial ranks and the sixth-order timing formula."""

import argparse
from collections import Counter
from pathlib import Path

import sympy as sp

from physics_cas import collision, collision_lean, hidden, lab, workflow
from physics_cas.collision_series import check, factor, propagate, read
from physics_cas.hidden_space import independent
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("design", "fit", "corrected", "conflict")


def inventory():
    results = []
    for m, degree in ((2, 8), (2, 10), (3, 6), (3, 8)):
        rep, space, _, _ = hidden.run({"fields": m, "degree": degree})
        n = len(space.modes)
        # In a homogeneous library only full transverse degree survives at z=0.
        pure = [{degree: level[degree]} if degree in level else {} for level in space.coefficients]
        rank = len(independent(pure))
        plan, kernel = collision.schedule(
            space, [sp.S.Zero] * n, sp.eye(n).tolist(), "few_backgrounds", sp.S.One
        )
        check(len(plan) == n and len(kernel) == n - rank)
        table = sp.Matrix([list(map(sp.Rational, p["weights"])) for p in plan])
        check(table.rank() == n and table[:rank, :].rank() == rank)
        if kernel:
            check(sp.Matrix(kernel).rank() == len(kernel))
            check((table[:rank, :] * sp.Matrix(kernel).T).is_zero_matrix)

        def counts(rows, key):
            return dict(sorted(Counter(str(key(p)) for p in rows).items()))

        results.append(
            {
                "fields": m,
                "degree": degree,
                "hidden": n,
                "vacuum_rank": rank,
                "with_background_needed": n - rank,
                "few_backgrounds": counts(plan, lambda p: p["pulse"]["power"]),
                "low_power": counts(rep["fit"]["plan"], lambda p: p["order"] - 2),
            }
        )
    return results


def sixth(k, d):
    c = 4 * d**2 * (1 + k * d**4)
    direct = 32 * k * d**2
    axial = -((8 * d + 24 * k * d**5) ** 2) / 2
    cascade = -(c**3) / 4
    total = direct + axial + cascade
    check(
        sp.expand(
            total - 32 * d**2 * (k - (1 + 3 * k * d**4) ** 2 - d**4 * (1 + k * d**4) ** 3 / 2)
        )
        == 0
    )
    return direct, axial, cascade, total


def verify_signal(pulse, out, k):
    _, d, h, a, b = read(pulse, 3)
    check(not any(h) and not any(d[1:]) and not any(a[:2] + a[3:] + b[:4] + b[5:]))
    x, y = a[2], b[4]
    parts = sixth(k, d[0])
    for label, side in (("right", a), ("left", b)):
        response = out[label]["delay"]
        C = 4 * d[0] ** 2 * (1 + k * d[0] ** 4)
        check(sp.Rational(response["2"]) == factor(2, side) * C * x**2 * y**2)
        check(response["4"] == "0")
        check(sp.Rational(response["6"]) == factor(6, side) * parts[-1] * x**4 * y**4)
    return dict(zip(("direct", "axial", "cascade", "total"), map(str, parts), strict=True))


def controls(runs):
    forecast = runs["test"]["forecast"][0]
    pulse = runs["test"]["input"]["forecast"][0]
    _, space, _, target = hidden.run(runs["target"]["input"])
    check(forecast == propagate(space, target, pulse))
    check(runs["target"]["example"]["deformation"] == runs["transfer"]["example"]["deformation"])
    # Same background, field species and polarizations. Change only the correction.
    data = {}
    for k in (0, 1, 2):
        out = forecast if k == 2 else propagate(space, (1, k), pulse)
        data[str(k)] = {"signal": out, "sixth": verify_signal(pulse, out, k)}
    wave = pulse | {"electric": ["0"] * 3}
    empty = propagate(space, target, wave)
    check(all(set(item["delay"].values()) == {"0"} for item in empty.values()))
    d, k = sp.symbols("d k")
    return {
        "probe": pulse,
        "vacuum": empty,
        "models": data,
        "formula": str(sp.factor(sixth(k, d)[-1])),
    }


def generate(folder, lean):
    flow = workflow.run(ROOT / "examples/workflow/collision.toml")
    runs = flow["results"]
    lab.write_file(folder / "collision.json", lab.encode(flow))
    for name, report in runs.items():
        lab.write_file(folder / (name + ".json"), lab.encode(report))
    lab.write_file(folder / "controls.json", lab.encode(controls(runs)))
    for name in LEAN:
        src = collision_lean.certificate(runs[name])
        lab.write_file(folder / (name + ".lean"), src)
        if lean:
            print(name, verify(src, theorem=THEOREM, also=collision_lean.LEMMAS), flush=True)
    lab.write_file(folder / "inventory.json", lab.encode(inventory()))


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("folder", type=Path)
    cli.add_argument("--verify", action="store_true")
    args = cli.parse_args()
    generate(args.folder, args.verify)
