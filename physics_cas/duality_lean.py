"""Lean claims about the compiled maps, branch laws and obstruction polynomials."""

import sympy as sp

from .duality_maps import Operator, a, candidates, check, poly, x
from .synthesis_lean import Proof, _real

LEMMAS = tuple(
    "Duality." + name
    for name in [
        "pullback",
        "amplitude",
        "geometry",
        "transport",
        "exterior",
        "angular",
        "cross",
        "selected",
        "ladder",
        "recover",
        "five",
        "identify",
    ]
)


def expr(p, arg):
    return (
        "("
        + (" + ".join(_real(c) + (f"*{arg}^{j}" if j else "") for (j,), c in p.terms()) or "0")
        + ")"
    )


def direct(proof, left, right, f, scale):
    y = expr(poly(f), "x")
    dp = expr(poly(f.diff(x)), "x")
    proof.claim(
        f"∀ x : ℝ, {expr(left.speed, 'x')} * {dp} = {_real(scale)} * {expr(right.speed, y)} ∧\n"
        f"    {expr(left.potential, 'x')} = {_real(scale)}^2 * {expr(right.potential, y)}",
        "intro x\n  constructor <;> ring",
    )


def obstruction(proof, case):
    """A Bezout combination eliminates every nonzero leading coefficient."""
    eqs = case["constraints"]
    g = eqs[0]
    weights = [poly(1, a)]
    for h in eqs[1:]:
        if g.degree() == 0:
            break
        u, v, g = g.gcdex(h)
        weights = [u * w for w in weights] + [v]
    check(len(g.terms()) == 1)
    (degree,), coeff = g.terms()[0]
    assumptions = " → ".join(f"{expr(p, 'a')} = 0" for p in eqs[: len(weights)])
    names = " ".join(f"h{j}" for j in range(len(weights)))
    terms = " + ".join(f"{expr(p, 'a')} * h{j}" for j, p in enumerate(weights) if not p.is_zero)
    proof.claim(
        f"∀ a : ℝ, a ≠ 0 → {assumptions} → False",
        f"intro a ha {names}\n  have hz : {_real(coeff)} * a^{degree} = 0 := by\n"
        f"    linear_combination {terms}\n  exact (by positivity : {_real(coeff)} * a^{degree} ≠ 0) hz",
    )


def generic(proof, report):
    left, right = (Operator.read(report["input"][k]) for k in ("source", "target"))
    if report["direction"] == "inverse":
        left, right = right, left
    case = candidates(left, right)
    check("common" in case, "Сертификат не охватывает простое сравнение степеней")
    if case["common"].is_one:
        obstruction(proof, case)
    for row in report["maps"]:
        if row["a"] not in ("isolated", "all_nonzero"):
            root = sp.Rational(row["a"])
            direct(proof, left, right, case["map"].subs(a, root), case["scale"].subs(a, root))


def family(proof, report):
    chosen = report["recovery"]["selected"]
    check(chosen == {"c": 4, "h": 6, "g": 4, "b": 2, "d": 1})
    for group in report["pairs"].values():
        for pair in group:
            if "blind" not in pair:
                continue
            t = _real(sp.Rational(pair["t"]))
            claims = [f"0 < {t}"]
            for i, key in enumerate(("source", "target"), 1):
                mode = pair[key]
                level = _real(mode["ell"] * (mode["ell"] + 1))
                charge, lam, val, peak, well = [
                    _real(sp.Rational(mode[k]))
                    for k in ("charge_squared", "lambda", "eigenvalue", "peak", "well")
                ]
                claims.extend(
                    [
                        f"Duality.q{i} {t} = {charge}",
                        f"Duality.branch 6 4 2 {charge} {level} {val} = 0",
                        f"{val} ≤ 0" if mode["branch"] == "E" else f"6 ≤ {val}",
                        f"0 < {lam}",
                        f"0 < {peak}",
                        f"{peak} < {well}",
                        f"0 < Duality.speed {charge} {lam} {peak}",
                        f"Duality.speed {charge} {lam} {well} < 0",
                    ]
                )
            slope, offset, k = map(
                sp.Rational, (pair["slope"], pair["offset"], pair["signed_scale"])
            )
            claims.extend(
                [
                    f"Duality.slope {t} = {_real(slope)}",
                    f"Duality.shift {t} = {_real(offset)}",
                    f"{_real(k)} * {_real(slope)} * {t} = 1",
                ]
            )
            proof.claim(
                " ∧\n    ".join(claims),
                "norm_num [Duality.q1, Duality.q2, Duality.speed, Duality.branch, Duality.slope, Duality.shift]",
            )
            ops = []
            for key in ("source", "target"):
                m = pair[key]
                q, lam, v = map(sp.Rational, (m["charge_squared"], m["lambda"], m["eigenvalue"]))
                p = poly(q * x**4 - 2 * x**3 + x**2 - lam)
                ops.append(Operator(p, p * poly(m["level"] - v * x + chosen["c"] * q * x**2)))
            direct(proof, *ops, slope * x + offset, k)


def certificate(report):
    proof = Proof()
    if "pairs" in report:
        family(proof, report)
    else:
        generic(proof, report)
    check(proof.claims, "Для вывода в Lean нужна рациональная карта или единичный НОД")
    src = proof.finish().split("import PhysicsCAS\n", 1)[1]
    return (
        "-- Polynomial identities for rational maps or a compiled obstruction.\n"
        "-- Search completeness, the perturbation model and numerical probes are external.\n"
        "import PhysicsCAS.Duality\n" + src + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
