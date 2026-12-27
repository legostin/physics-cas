"""Check polynomial elimination on every point of each compiled calibration cell."""

from fractions import Fraction as Q
from math import comb

from . import reciprocity
from .campaign_lean import Certificates
from .levels_models import number
from .reciprocity_fit import T, coeffs, controls, expr
from .reciprocity_predict import independently
from .reciprocity_rows import at, check, parse
from .synthesis_lean import _real

LEMMAS = tuple(
    "ReciprocityLaw." + name
    for name in (
        "compile",
        "symmetric",
        "transfer",
        "reciprocal",
        "four",
        "selected",
        "directions",
        "sidebands",
        "realize",
        "contrast",
        "improve",
    )
)


def total(parts):
    return "(" + " + ".join(parts or ["(0 : ℝ)"]) + ")"


def polynomial(v, l, h):
    c = coeffs(v.subs(T, l + (h - l) * T)) if hasattr(v, "subs") else (Q(v),)
    return total(
        [_real(a) + (" * x" if i == 1 else f" * x^{i}" if i else "") for i, a in enumerate(c) if a]
    )


def bern(v, l, h, d=None, positive=False):
    values = controls(v, l, h, d)
    base = min(values) if positive else Q(0)
    check(min(values) >= 0 and (not positive or base > 0))
    parts = [_real(base)] if base else []
    n = len(values) - 1
    for i, w in enumerate(values):
        if w > base:
            s = _real((w - base) * comb(n, i))
            if i:
                s += f" * x^{i}"
            if n - i:
                s += f" * (1-x)^{n - i}"
            parts.append(s)
    return total(parts)


def lower(proof, p, segment, cell):
    low = Q(cell["lower"])
    if not low:
        return
    probes = {v.name: v for v in p.probes}
    l, h = map(Q, cell["span"])
    y = [0, 0]
    d = 0
    constraints = []
    combination = []
    for i, (name, sign, co) in enumerate(cell["terms"]):
        z = probes[name]
        q = expr(tuple(map(Q, co)))
        d += q * z.width
        terms = []
        for j, row in enumerate(z.columns):
            if any(row):
                terms.append(f"{polynomial(sign * expr(row), l, h)} * z{j}")
        terms.append(f"{_real(z.width)} * k")
        rhs = []
        for j, row in enumerate(z.residuals(segment)):
            y[j] += sign * q * expr(row)
            rhs.append(polynomial(sign * expr(row), l, h))
        val = rhs[0] if rhs[0] == rhs[1] else f"((1-u)*{rhs[0]}+u*{rhs[1]})"
        constraints.append(f"{val} ≤ {total(terms)}")
        combination.append(f"{bern(q, l, h)} * h{i}")
    degree = max(len(coeffs(v)) for v in [*y, d]) - 1
    mass = bern(d, l, h, degree, True)
    a, b = (bern(v - low * d, l, h, degree) for v in y)
    residual = a if a == b else f"((1-u)*{a}+u*{b})"
    names = " ".join(f"z{i}" for i in range(len(p.indices)))
    goal = f"∀ x u k {names} : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ u → u ≤ 1 →\n    "
    goal += " →\n    ".join([*constraints, f"{_real(low)} ≤ k"])
    steps = [
        "intro x u k "
        + names
        + " hx hx' hu hu' "
        + " ".join(f"h{i}" for i in range(len(constraints))),
        "have bx : 0 ≤ 1-x := sub_nonneg.mpr hx'",
        "have bu : 0 ≤ 1-u := sub_nonneg.mpr hu'",
        f"have mass : 0 < {mass} := by positivity",
        f"have slack : 0 ≤ {residual} := by positivity",
        "apply ReciprocityLaw.contrast mass",
        "linear_combination " + " +\n    ".join([*combination, "slack"]),
    ]
    proof.claim(goal, "\n  ".join(steps))


def upper(proof, p, segment, fit):
    """Use the same fitted matrix for every signed constraint."""
    t, u, k = map(Q, (fit["calibration"], fit["weight"], fit["upper"]))
    x = list(map(Q, fit["nuisance"]))
    proof.number(f"(-1 : ℝ) ≤ {_real(t)} ∧ {_real(t)} ≤ 1 ∧ (0 : ℝ) ≤ {_real(u)} ∧ {_real(u)} ≤ 1")
    defs = [f"fit{i}" for i in range(len(x))]
    proof.blocks.extend(
        f"noncomputable def {name} : ℝ := {_real(v)}" for name, v in zip(defs, x, strict=True)
    )
    parts = []
    for z in p.probes:
        y0, y1 = (at(a, t) for a in z.residuals(segment))
        lhs = total(
            [
                f"{_real(at(c, t))} * {name}"
                for c, name in zip(z.columns, defs, strict=True)
                if at(c, t)
            ]
        )
        rhs = y0 + u * (y1 - y0)
        parts.append(
            f"{lhs} = {_real(rhs)}" if k == 0 else f"|{lhs} - {_real(rhs)}| ≤ {_real(z.width * k)}"
        )
    for i in range(0, len(parts), 5):
        proof.claim(" ∧\n    ".join(parts[i : i + 5]), "norm_num [" + ",".join(defs) + "]")


def certificate(report):
    r = reciprocity.audit(report)
    p = parse({k: v for k, v in r["input"].items() if k != "later"})
    proof = Certificates()
    for name, v in r["hypotheses"].items():
        for c in v["pieces"]:
            lower(proof, p, p.targets[name], c)
        proof.number(f"{_real(Q(r['lower']))} ≤ {_real(Q(v['lower']))}")
        if name == r["best"]:
            upper(proof, p, p.targets[name], v)
    if "validation" in r:
        for key in r["validation"]["failed"]:
            a, b = map(Q, r["predictions"]["bands"][key])
            m, e = map(number, r["input"]["later"][key])
            proof.number(
                f"{_real(m)} + {_real(e)} < {_real(a)}"
                if m + e < a
                else f"{_real(b)} < {_real(m)} - {_real(e)}"
            )
        for key, v in r["validation"]["check"].items():
            independent, zero = independently(r, key, r["input"]["later"][key])
            for c in v["pieces"]:
                lower(proof, independent, zero, c)
            if Q(v["lower"]) > 1:
                proof.number(f"(1 : ℝ) < {_real(Q(v['lower']))}")
    elif r["status"] == "refuted":
        proof.number(f"(1 : ℝ) < {_real(Q(r['lower']))}")
    return (
        "-- Verified over each compiled cell and the whole signal segment. Assembly of\n"
        "-- the physical rows, substitutions at the best upper point and the cell partition are external.\n"
        "import PhysicsCAS.Reciprocity\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
