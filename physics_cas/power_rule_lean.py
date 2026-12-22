"""Prove the sign rule directly from calibrated rational measurements."""

from fractions import Fraction as Q
from math import comb

import sympy as sp

from .drive_models import check
from .power_contrast import cross, fractions
from .rational_box import axis
from .response_lean import bind, poly
from .synthesis_lean import _linear, _real


def positive(f, params, bounds, basis):
    """Convert one axis at a time to a homogeneous Bernstein polynomial."""
    steps = []
    args = params
    for j, (x, r) in enumerate(zip(params, bounds, strict=True)):
        d = max(sp.degree(t, x) for t in basis)
        if sp.degree(f, x) <= 0:
            continue
        if r.lo == r.hi:
            steps.append(f"have fixed{j} := le_antisymm h{j} l{j}")
            steps.append(f"rw [fixed{j}]")
            f = f.subs(x, r.lo)
            continue
        s, t = sp.Dummy(), sp.Dummy()
        args = args + (s, t)
        a, b = "z" + str(len(args) - 2), "z" + str(len(args) - 1)
        terms = sp.Poly(f, x).terms()
        f = sum(
            c * value * comb(d, i) * s**i * t ** (d - i)
            for (power,), c in terms
            for i, value in enumerate(axis(int(d), r.lo, r.hi, power))
        )
        body = poly(f, args)
        steps.extend(
            [
                f"refine ScaleLaw.segment {d} (by norm_num) (fun {a} {b} => {body}) ?_ ?_ l{j} h{j}",
                "swap",
                "· ring",
                f"intro {a} {b} sa{j} sb{j}",
            ]
        )
    if not f.free_symbols:
        check(f >= 0)
        return steps + ["norm_num"]
    # The final polynomial is the list of nonnegative tensor controls.
    check(all(c >= 0 for c in sp.Poly(f, *args).coeffs()))
    return steps + ["positivity"]


def decision(proof, p, pair, item, side):
    m = p.models[pair.split("|")[side]]
    keys = list(item["weights"])
    weights = [(-1) ** side * item["weights"][k] for k in keys]
    floor = Q(item["gain_floor"])
    noise = Q(item["noise"])
    L = Q(item["signal_bounds"][side])
    cols, den = cross(p, m, keys)
    num = sum(c * v for c, v in zip(cols, weights, strict=True))

    def fmt(f):
        return poly(f, m.params) if m.params else _real(f)

    rows = fractions(p, m, keys)
    ratios = [f"({fmt(n)}/{fmt(d)})" for n, d in rows]
    errors = [p.points[k][3] for k in keys]
    terms = [f"{_real(v)} * {r}" for v, r in zip(weights, ratios, strict=True)]
    ids = range(len(keys))
    args = bind(len(m.params))
    values = " ".join("y" + str(i) for i in ids)
    conditions = []
    headers = []
    for i, r in enumerate(m.bounds):
        conditions.extend([f"{_real(r.lo)} ≤ z{i}", f"z{i} ≤ {_real(r.hi)}"])
        headers.extend([f"l{i}", f"h{i}"])
    for i in ids:
        conditions.extend(
            [f"0 < {fmt(rows[i][1])}", f"|g*{ratios[i]}+b-y{i}| ≤ {_real(errors[i])}"]
        )
        headers.extend([f"d{i}", f"e{i}"])
    out = _linear(weights).replace(" * z", " * y")
    goal = f"∀ {args} g b {values} : ℝ, " + " →\n  ".join(
        [f"{_real(floor)} ≤ g", *conditions, "0 < " + out]
    )
    steps = [
        f"intro {args} g b {values} low " + " ".join(headers),
        f"have pos : 0 ≤ {fmt(num - L * den)} := by",
    ]
    steps.extend("  " + s for s in positive(num - L * den, m.params, m.bounds, [*cols, den]))
    denom = " * ".join(fmt(d) for _, d in rows)
    top = " + ".join(
        f"{_real(w)}*{fmt(n)}*" + " * ".join(fmt(d) for j, (_, d) in enumerate(rows) if i != j)
        for i, (w, (n, _)) in enumerate(zip(weights, rows, strict=True))
    )
    signal = " + ".join(terms)
    names = " ".join(f"n{i} a{i}" for i in ids)
    nz = " ".join(f"0 < a{i} →" for i in ids)
    rhs = " + ".join(
        f"{_real(w)}*n{i}*" + " * ".join(f"a{j}" for j in ids if j != i)
        for i, w in enumerate(weights)
    )
    lhs = " + ".join(f"{_real(w)}*(n{i}/a{i})" for i, w in enumerate(weights))
    bottom = " * ".join(f"a{i}" for i in ids)
    vals = " ".join(fmt(c) for row in rows for c in row)
    hypotheses = " ".join(f"d{i}" for i in ids)
    steps.extend(
        [
            f"have eq : {signal} = ({top}) / ({denom}) := by",
            f"  have merge : ∀ {names} : ℝ, {nz} {lhs} = ({rhs})/({bottom}) := by",
            "    intros",
            "    field_simp",
            f"  exact merge {vals} {hypotheses}",
            f"have hs : {_real(L)} ≤ {signal} := by",
            "  rw [eq]",
            f"  apply (le_div_iff₀ (show 0 < {denom} by positivity)).mpr",
            "  linear_combination pos",
            f"have hg := (show (0:ℝ) ≤ {_real(floor)} by norm_num).trans low",
            f"have gap : 0 < {_real(floor)}*{_real(L)}-{_real(noise)} := by norm_num",
        ]
    )
    parts = [
        "gap",
        "mul_le_mul_of_nonneg_left hs hg",
        f"mul_le_mul_of_nonneg_right low (show (0:ℝ) ≤ {_real(L)} by norm_num)",
    ]
    for i, w in enumerate(weights):
        if w:
            steps.append(f"have b{i} := (abs_le.mp e{i}).{2 if w > 0 else 1}")
            parts.append(f"{abs(w)} * b{i}")
    steps.append("linear_combination " + " + ".join(parts))
    proof.claim(goal, "\n  ".join(steps))
