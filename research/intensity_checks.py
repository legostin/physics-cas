"""Independent tensor, interpolation and exhaustive design checks for study 059."""

import argparse
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

import sympy as sp

from physics_cas import (
    amplitude_lean,
    intensity,
    intensity_lean,
    lab,
    resilient,
    workflow,
)
from physics_cas.intensity_laws import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .amplitude_checks import com

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("two", "left", "pairs", "reference", "screen")


def tensor(f, k, t, z, h, terms):
    return (-1) ** (h - 1) * k**h / (z * t ** (h - 1)) + sum(
        Q(c) * t**a * z**b * f ** (h - i) * k**i for i, a, b, c in terms
    )


def grid_check(runs):
    r = runs["two"]
    for side in ("left", "right"):
        check(runs[side]["law"] == r["branches"][side])
    left, right = (r["branches"][key] for key in ("left", "right"))
    opened = runs["left"]["input"]
    count = 0
    for mu, readings in zip(opened["masses2"], opened["grid"], strict=True):
        m = Q(mu)
        for j, row in enumerate(readings):
            for n, v in enumerate(row):
                t, s = -1 / (m + 2 + j), Q(n + 1)
                q2 = m + 2 * s
                cos = 1 + t * q2 / s**2
                check(-1 < cos < 1)
                z = -s * (s + t)
                y = sum(
                    tensor(f, k, t, z, 2, left) ** 2
                    for f, k in [(0, -(s**2) * (1 + cos)), (2 * t, -m * t)]
                )
                check(y == Q(v))
                count += 1
    check(count == 588)
    separated = 0
    for m, q, w in product([1, 2, 3], [2, 3, 4], [Q(1, 3), 1, 2]):
        values = []
        for sign in (-1, 1):
            s, u, t, f, k, _ = com(m, q, w, sign)
            check(k == (2 * s * u - m * t if sign == -1 else -m * t))
            values.append([tensor(f, k, t, s * u, 2, c) ** 2 for c in (left, right)])
        x, y = map(sum, zip(*values, strict=True))
        check((x == y) == (m != 3))
        separated += int(values[0][0] != values[0][1])
    check(separated == 27)
    return {"raw_grid": count, "helicity_contrasts": separated}


def rank(h, masses, d):
    # Rebuild by differencing the actual forward maps for individual monomials.
    t, z = sp.symbols("t z")
    rows = {}
    n = 0
    for i in range(h + 1):
        keys = [(a, b) for a in range(d + 1) for b in range(d + 1) if a + 2 * b + i + h <= d]
        if i == 0 and h == 2:
            keys.append((-1, 0))
        for a, b in keys:
            for m in masses:
                v = 0
                for f, k in ((0, 2 * z - m * t), (2 * t, -m * t)):
                    plus, minus = (tensor(f, k, t, z, h, [[i, a, b, str(c)]]) for c in (1, -1))
                    v += plus**2 - minus**2
                for exp, c in sp.Poly(sp.expand(v * z * t ** (h - 1)), t, z).as_dict().items():
                    rows.setdefault((m, exp), {})[n] = c
            n += 1
    a = sp.SparseMatrix(
        len(rows), n, {(j, k): v for j, row in enumerate(rows.values()) for k, v in row.items()}
    )
    return n - len(a.rref()[1])


def family():
    t, z, x = sp.symbols("t z x")
    trials = []
    for h in range(1, 5):
        masses = list(range(1, h + 1))
        d = 6 * h - 1
        r = intensity.study({"spin": h, "degree": d, "masses2": list(map(str, masses))})
        check(r["first_weight"] == d and r["trials"][-1]["nullity"] == 1)
        if h < 3:
            check(rank(h, masses, d - 1) == 0 and rank(h, masses, d) == 1)
        at = intensity.observe(r, {"masses2": [str(h + 1)]})
        check(at["status"] == "injective" and not at["trials"][-1]["nullity"])
        # Reconstruct the unique direction by independent polynomial interpolation.
        y = sp.interpolate(
            [
                (m, -((2 * z - m * t) ** (2 * h)) / (-m) ** h - (-m) ** h * t ** (2 * h))
                for m in masses
            ],
            x,
        )
        v = sum(
            2 ** (h - i) * (-x) ** i * t**a * z**b * sp.Rational(c)
            for i, a, b, c in r["difference_half"]
        )
        check(sp.expand(v - y - (-x) ** h * t ** (2 * h)) == 0)
        trials.append(
            {
                "spin": h,
                **r["trials"][-1],
                "extra_mass_nullity": at["trials"][-1]["nullity"],
                "independent_rank": h <= 2,
            }
        )
    return trials


def designs(runs):
    r = runs["plan"]
    spec = r["input"]
    keys = sorted(spec["scans"])
    raw = spec["intensity"]
    masses = list(map(Q, raw["amplitude"]["masses2"]))
    widths, labs, ideal = {}, set(), {}
    for i, key in enumerate(keys):
        idx, t, s, u = raw["pairs"][key]
        g, e, f, cost = spec["scans"][key]
        check(t == "-1" and cost == 2 and e == f == "1/100" and idx == int(key[-1]))
        m = masses[idx]
        labs.add(g)

        def base(x, m=m):
            z = x * (1 - x)
            return (2 * z + m) ** 2 / z, m**2 / z

        a, b = base(Q(s)), base(Q(u))
        widths[g, idx] = 2 * Q(e) / abs(a[1] - b[1])
        # beta=1/2, delta=1. Only one polarization changes.
        vals = [p**2 + (q + 2 - 2 * m) ** 2 + i + 1 for p, q in (a, b)]
        ideal[key] = list(map(str, vals))
    check(len(labs) == 4 and len(widths) == len(keys) == 8)
    opened = runs["opened"]["input"]["opened"]
    check(sorted(opened) == r["plan"]["selected"])
    check({k for k in opened if opened[k] != ideal[k]} == {"b0", "b1"})
    # Independent background per pair. Any unpaired reading has zero information.
    # Delete the union of the faulty labs in two possible explanations.
    feasible = {}
    for mask in range(1 << len(keys)):
        selected = [k for i, k in enumerate(keys) if mask >> i & 1]
        worst = Q(0)
        for keep in combinations(sorted(labs), 2):
            spans = []
            for j in range(2):
                w = [
                    widths[g, j]
                    for k in selected
                    if int(k[-1]) == j and (g := spec["scans"][k][0]) in keep
                ]
                if w:
                    spans.append(min(w))
            if len(spans) < 2:
                break
            worst = max(worst, sum(spans) / (2 * abs(masses[0] - masses[1])))
        else:
            if worst <= Q(spec["tolerance"]):
                feasible[mask] = (2 * len(selected), selected, str(worst))
    best = min(feasible.values())
    check(best == tuple(r["plan"][k] for k in ("cost", "selected", "diameter")))
    ok = sum(
        sum(1 << i for i in range(8) if bits >> (2 * i) & 3 == 3) in feasible
        for bits in range(65536)
    )
    return {
        "subsets": 65536,
        "successful": ok,
        "best": list(best),
        "ideal": ideal,
        "widths": {g: [str(widths[g, i]) for i in range(2)] for g in sorted(labs)},
    }


def generate(folder, lean):
    flow = workflow.run(ROOT / "examples/workflow/intensity.toml")
    runs = flow["results"]
    lab.write_file(folder / "intensity.json", lab.encode(flow))
    for key, item in runs.items():
        if item["format"] == resilient.FORMAT:
            resilient.audit(item)
        lab.write_file(folder / (key + ".json"), lab.encode(item))
    controls = {"grid": grid_check(runs), "family": family(), "design": designs(runs)}
    lab.write_file(folder / "controls.json", lab.encode(controls))
    for name in LEAN:
        api = amplitude_lean if name == "screen" else intensity_lean
        src = api.certificate(runs[name])
        lab.write_file(folder / (name + ".lean"), src)
        if lean:
            print(name, verify(src, theorem=THEOREM, also=api.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    generate(args.folder, args.verify)
