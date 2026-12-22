"""Lean certificates for the compiled error bounds, sparse choices, and radial cuts."""

from fractions import Fraction as Q

import sympy as sp

from .drive_lean import linear, symbols
from .enclose_linear import abs_mat, compile_law
from .relation_lean import RelationProof
from .repair_fit import unpack
from .synthesis_lean import _linear, _real

LEMMAS = tuple("Enclose." + n for n in ("shared", "refine", "residue", "gain", "separate", "line"))


def radii(proof, row):
    if "radius" not in row:
        return
    h = list(map(Q, row["offset"]))
    n = len(h)
    k = sp.eye(n) - sp.Matrix([list(map(Q, r)) for r in row["feedback"]])
    faces = [(tuple(map(Q, k.row(i))), h[i]) for i in range(n)]
    for i, w in enumerate(k.inv().tolist()):
        weights = list(map(Q, w))
        exact = sum(v * t for v, t in zip(weights, h, strict=True))
        goal = tuple(int(j == i) for j in range(n))
        proof.bound(faces, goal, exact, weights)
        proof.claim(f"{_real(exact)} ≤ {_real(row['radius'][i])}", "norm_num")


def minimax(proof, m, record):
    fit = record["minimax"]
    n = m.center.rows
    width = sum((abs_mat(e[:, -1]) for e in m.errors), sp.zeros(n, 1))
    cols = [m.names.index(v) for v in record["names"]] + [m.size]
    rows = [[Q(v / width[i]) for v in m.center[i, cols]] for i in range(n)]
    w = unpack(fit["dual"], n)
    distance = Q(fit["distance"])
    if distance:
        ids = sorted(w)
        cond = [f"|{_linear(rows[j][:-1])} + {_real(rows[j][-1])}| ≤ e" for j in ids]
        names = symbols(range(len(cols) - 1))
        goal = f"∀ {names} e : ℝ, " + " →\n  ".join([*cond, f"{_real(distance)} ≤ e"])
        proof.claim(
            goal,
            f"intro {names} e "
            + " ".join(f"h{i}" for i in ids)
            + "\n  linear_combination "
            + linear(w),
        )
    point = [_real(v) for v in fit["point"]]
    facts = []
    for row in rows:
        terms = [f"{_real(v)} * {x}" for v, x in zip(row[:-1], point, strict=True)]
        expr = " + ".join(terms + [_real(row[-1])])
        facts.append(f"|{expr}| ≤ {_real(distance)}")
    for i in range(0, n, 6):
        proof.claim(" ∧\n  ".join(facts[i : i + 6]), "norm_num [abs_le]")


def distance(proof, report):
    inp = report["input"]
    zs = [tuple(map(Q, row)) for row in inp["distances"]]
    b = report["bracket"]
    if b["status"] != "bracketed":
        return
    for lower in b["lower"]["trials"]:
        lower_bound(proof, zs, lower)
    for upper in b["upper"]["trials"]:
        if upper["status"] == "witness":
            upper_bound(proof, zs, upper)


def lower_bound(proof, zs, lower):
    i, j = lower["powers"]
    if "slope_min" in lower:
        lo, l, r = lower["slope_min"]
        hi, s, t = lower["slope_max"]
        f = Q(lower["factor"])
        faces = []
        for k, sign in [(l, 1), (r, -1), (s, -1), (t, 1)]:
            z, _, _, v, d = zs[k]
            x = 1 + z
            faces.append(
                ((sign, sign * x ** (j - i)), sign * 10000 / ((v - sign * f * d) ** 2 * x**i))
            )
        w = 1 / (faces[0][0][1] * (-1) - faces[1][0][1])
        u = 1 / (faces[2][0][1] + faces[3][0][1])
        proof.bound(faces, (0, 0), Q(hi) - Q(lo), [w, w, u, u])
        proof.claim(f"{_real(hi)} < {_real(lo)}", "norm_num")
        return
    l, r = lower["pair"]
    f = Q(lower["factor"])
    a, b = map(Q, lower["coefficients"])
    x, y = 1 + zs[l][0], 1 + zs[r][0]
    u = x ** (j - i)
    v = y ** (j - i)
    lo = 10000 / ((zs[l][3] + f * zs[l][4]) ** 2 * x**i)
    hi = 10000 / ((zs[r][3] - f * zs[r][4]) ** 2 * y**i)
    goal = f"""∀ A B X : ℝ, X ≤ {_real(u)} →
  {_real(lo)} ≤ A+B*{_real(u)} →
  A+B*{_real(v)} ≤ {_real(hi)} →
  {_real(a)}+{_real(b)}*X ≤ A+B*X"""
    proof.claim(
        goal,
        f"""intro A B X hx hl hu
  apply Enclose.line (l := {_real(u)}) (r := {_real(v)}) (by norm_num) hx
  · exact le_trans (by norm_num : _ ≤ {_real(lo)}) hl
  · exact le_trans hu (by norm_num)""",
    )
    proof.claim(f"{_real(lower['first'][1])} < {_real(lower['required'])}", "norm_num")


def upper_bound(proof, zs, upper):
    i, j = upper["powers"]
    f = Q(upper["factor"])
    a, b = map(Q, upper["coefficients"])
    for (z, m, e, h, d), (l, r) in zip(zs, upper["distances"], strict=True):
        x = 1 + z
        rate = f"({_real(a)}*{_real(x)}^{i}+{_real(b)}*{_real(x)}^{j})"
        proof.claim(
            f"""{_real(m - f * e)} ≤ {_real(l)} ∧ {_real(r)} ≤ {_real(m + f * e)} ∧
  10000 ≤ {_real(h + f * d)}^2 * {rate} ∧ {_real(h - f * d)}^2 * {rate} ≤ 10000""",
            "norm_num",
        )


def certificate(r):
    proof = RelationProof()
    if "systems" in r:
        rows = r["systems"]
        radii(proof, rows.get("refined", rows["hidden"]))
        if (plan := r.get("plan")) and plan["status"] == "guaranteed":
            p = plan["trials"][plan["index"]]
            lower = p["responses"][p["low"]][1]
            upper = p["responses"][p["high"]][0]
            a = r["input"]["probes"]
            gap = f"({_real(p['margin'])}+{_real(p['loss'])})"
            pivot = _real(p["pivot"])
            proof.claim(
                f"""{_real(lower)} + {gap} ≤ {pivot} ∧ {pivot} + {gap} ≤ {_real(upper)} ∧
  {_real(a["error"])} * {_real(p["amplifier"])} < {_real(p["margin"])} * {_real(a["strength"])}""",
                "norm_num",
            )
    elif "bracket" in r:
        distance(proof, r)
    else:
        system = compile_law({k: v for k, v in r["input"].items() if k != "terms"})
        for row in r["trials"] if "trials" in r else [r["linear"]]:
            if "minimax" in row:
                minimax(proof, system, row)
            else:
                radii(proof, row)
    return (
        "-- Compiled inequalities. Data reduction, coverage, reconstruction,\n"
        "-- directed quadrature and selection are checked externally.\n"
        "import PhysicsCAS.Enclose\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
