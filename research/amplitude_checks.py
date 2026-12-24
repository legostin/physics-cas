"""Controls for study 058, independent of the sparse Ward map and robust planner."""

import argparse
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

import sympy as sp

from physics_cas import amplitude_lean, lab, resilient, workflow
from physics_cas.amplitude_search import search
from physics_cas.amplitude_ward import VARIABLES, A, B, C, D, S, T, U, W, check, indices
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("photon", "mixed", "gravity", "single", "both", "squared", "higher", "screen")


def ranks(j, h, r):
    """Rebuild all rows from symbolic substitutions instead of differentiating indices."""
    grouped = {}
    z = sp.Symbol("z")
    polynomials = [
        sp.prod(x**k for x, k in zip(VARIABLES, p, strict=True))
        for p in indices(j, h, j + h + 2 + 2 * r)
    ]
    n = len(polynomials)

    def add(block, i, expr):
        for k, v in sp.Poly(expr, *VARIABLES, z).as_dict().items():
            grouped.setdefault((block, k), {})[i] = int(v)

    for i, q in enumerate(polynomials):
        add(0, i, q.subs(S, 0))
        add(1, i, q.subs(U, 0))
        add(2, i, sp.expand(q.xreplace({A: A + z * S, B: B + z * T, W: W + z * D})).coeff(z))
        add(3, i, sp.expand(q.xreplace({C: C + z * U, D: D + z * T, W: W + z * B})).coeff(z))
        if j == h:
            add(4, i, q - q.xreplace({A: C, B: D, C: A, D: B, S: U, U: S}))
    add(0, n, U * (-U) ** r * A**j * (C + D) ** h)
    add(1, n, S * (-S) ** r * (A + B) ** j * C**h)
    m = sp.SparseMatrix(
        len(grouped),
        n + 1,
        {(i, j): v for i, row in enumerate(grouped.values()) for j, v in row.items()},
    )
    return n, len(m[:, :n].rref()[1]), len(m.rref()[1])


def sweep():
    output = []
    for j in range(1, 6):
        for h in range(j + 1):
            report, _ = search({"spin": [j, h], "pole_cap": 4})
            r = report["pole"]
            check(r == j - 1)
            trial = report["trials"][-1]
            if j <= 3:
                for k in range(r + 1):
                    n, rank, augmented = ranks(j, h, k)
                    check(n == report["trials"][k]["columns"])
                    if k == r:
                        check(rank == augmented == trial["rank"])
                    else:
                        check(augmented == rank + 1)
            output.append(
                {
                    "spin": [j, h],
                    "pole": r,
                    "nullity": trial["dimension"],
                    "columns": trial["columns"],
                    "independent_rank_check": j <= 3,
                }
            )
    return output


def com(mass, q, z, sign):
    """Contract actual complex four-vectors and check with a gauge shift on both legs."""
    m, q, z = map(sp.Rational, (mass, q, z))
    c, v = (1 - z**2) / (1 + z**2), 2 * z / (1 + z**2)
    e = (q * q - m) / (2 * q)
    p = sp.Matrix([q - e, 0, 0, -e])
    k = sp.Matrix([e, 0, 0, e])
    l = sp.Matrix([-e, -e * v, 0, -e * c])
    a = sp.Matrix([0, 1, sp.I, 0])
    b = sp.Matrix([0, c, sign * sp.I, -v])
    metric = sp.diag(1, -1, -1, -1)

    def dot(x, y):
        return sp.expand((x.T * metric * y)[0])

    other = -p - k - l
    check(dot(p, p) == dot(other, other) == m and dot(k, k) == dot(l, l) == 0)
    s, u, t = dot(p, k), dot(p, l), dot(k, l)
    check(s + u + t == 0 and s > 0 and u < 0 and t < 0)
    observed = None
    for x, y in [(a, b), (a + 2 * k, b - 3 * l)]:
        check(dot(x, x) == dot(y, y) == dot(k, x) == dot(l, y) == 0)
        ga = k * x.T - x * k.T
        gb = l * y.T - y * l.T
        f = sp.expand(-sp.trace(ga * metric * gb * metric) / 2)
        # Scalar exchange diagrams, then the scalar QED contact.
        photon = dot(p, x) * dot(p + k, y) / s + dot(p + l, x) * dot(p, y) / u - dot(x, y)
        amp = sp.expand(photon * s * u)
        gravity = sp.cancel(-s * u * photon**2 / t)
        check(f * (2 * amp + m * f) == 0)
        current = (s, u, t, f, amp, gravity)
        if observed is not None:
            check(observed == current)
        observed = current
    return tuple(map(Q, observed))


def kinematics(runs):
    vals = {}
    parent = runs["planes"]
    spec = parent["input"]
    blind = runs["gravity"]["four_dimensional"]["shadows"]["local1_1"]
    check(blind == {"local0_0": "1/2", "local1_1": "1"})
    for name, (q, z, sign, idx) in spec["probes"].items():
        row = parent["probes"][name]
        s, u, t, f, k, g = com(spec["masses2"][idx], q, z, sign)
        check([str(s), str(u), str(t), str(g)] == [row[j] for j in ("s", "u", "t", "base")])
        check([str(y) for y in (f * f / t, f * f, t * f * f, f * k)] == row["row"])
        vals[name] = str(g + f * k + f * f / 2)
    readings = runs["opened"]["input"]["opened"]
    check(set(readings) == set(runs["plan"]["plan"]["selected"]))
    check({k for k in readings if vals[k] != readings[k]} == {"b0", "b1"})
    for m, q, z, sign in product([0, 1, 10], [4, 5, 7], [Q(1, 3), 1, 2, 3], [-1, 1]):
        s, u, t, f, k, g = com(m, q, z, sign)
        check((f == 0 and k != 0) if sign == -1 else (f == 2 * t and k == -m * t))
    return vals


def designs(runs):
    """Independent elimination of three nuisance parameters on any pair of retained labs."""
    r = runs["plan"]
    scans = r["input"]["scans"]
    rows = runs["planes"]["probes"]
    keys = sorted(scans)
    labs = sorted({v[0] for v in scans.values()})
    check(len(labs) == 4 and len(keys) == 8 and all(v[2] == 1 for v in scans.values()))
    check(r["input"]["faults"] == 1 and r["input"]["target"] == ["0", "0", "0", "1"])
    limits = {}
    for lab_name in labs:
        i, j = [k for k in keys if scans[k][0] == lab_name]
        a, b = rows[i], rows[j]
        check(a["row"][:3] == b["row"][:3] and a["t"] == b["t"])
        slope = abs(Q(a["row"][3]) - Q(b["row"][3]))
        limits[lab_name] = 2 * (Q(scans[i][1]) + Q(scans[j][1])) / slope
    check(len({v["t"] for v in rows.values()}) == 4)
    plans = []
    total = 0
    for k in range(9):
        for subset in combinations(keys, k):
            total += 1
            complete = {g for g in labs if sum(scans[i][0] == g for i in subset) == 2}
            widths = []
            for retained in combinations(labs, 2):
                both = complete.intersection(retained)
                if not both:
                    break
                widths.append(min(limits[x] for x in both))
            else:
                if max(widths) <= Q(r["input"]["tolerance"]):
                    plans.append((k, list(subset), str(max(widths))))
    answer = min(plans)
    check(answer == tuple(r["plan"][key] for key in ("cost", "selected", "diameter")))
    check(len(runs["opened"]["ranges"]) == 1)
    width = limits["labC"]
    check(runs["opened"]["ranges"] == [[str(1 - width / 2), str(1 + width / 2)]])
    return {
        "subsets": total,
        "successful": len(plans),
        "best": answer,
        "diameters": {k: str(v) for k, v in limits.items()},
    }


def controls(runs):
    m = sp.Symbol("m")
    gram = sp.Matrix(
        [[m, S, U, A, C], [S, 0, T, 0, D], [U, T, 0, B, 0], [A, 0, B, 0, W], [C, D, 0, W, 0]]
    )
    f, k = T * W - B * D, U * A * (C + D) + S * (A + B) * C - S * U * W
    check(sp.expand(gram.det() - f * (2 * k + m * f)) == 0)
    return {
        "determinant": str(sp.factor(gram.det())),
        "scan": sweep(),
        "ideal": kinematics(runs),
        "design": designs(runs),
    }


def generate(folder, lean):
    flow = workflow.run(ROOT / "examples/workflow/amplitude.toml")
    runs = flow["results"]
    lab.write_file(folder / "amplitude.json", lab.encode(flow))
    for key, item in runs.items():
        if item["format"] == resilient.FORMAT:
            resilient.audit(item)
        lab.write_file(folder / (key + ".json"), lab.encode(item))
    lab.write_file(folder / "controls.json", lab.encode(controls(runs)))
    for name in LEAN:
        src = amplitude_lean.certificate(runs[name])
        lab.write_file(folder / (name + ".lean"), src)
        if lean:
            print(name, verify(src, theorem=THEOREM, also=amplitude_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    generate(args.folder, args.verify)
