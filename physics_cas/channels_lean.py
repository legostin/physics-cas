"""Compile polynomial realizations and exact linear identities into Lean."""

import sympy as sp

from .channels_inverse import check, solve
from .expressions import Expressions
from .synthesis_lean import Proof, _real

LEMMAS = tuple(
    "Channels." + k
    for k in (
        "spectrum",
        "axial",
        "radial",
        "cancellation",
        "reciprocal",
        "power",
        "weights",
        "telescope",
        "nextPower",
        "difference",
        "latentError",
        "predictionError",
        "gain",
        "total",
        "obstruction",
    )
)


def render(expr, coords):
    def walk(v):
        if v.is_Rational:
            return _real(v)
        if v.is_Symbol:
            return f"z{coords.index(v)}"
        if v.is_Pow:
            check(v.exp.is_Integer and v.exp > 0)
            return f"({walk(v.base)}^{int(v.exp)})"
        check(v.is_Mul or v.is_Add)
        op = "*" if v.is_Mul else " + "
        return "(" + op.join(map(walk, v.args)) + ")"

    return walk(sp.factor(expr))


def realization(proof, spec):
    _, models, coords = solve(spec)
    env = Expressions(coords)
    trace = env.parse(spec["trace"])
    det = env.parse(spec["determinant"])
    names = " ".join(f"z{i}" for i in range(len(coords)))
    check(0 < len(models) <= 16, "Для вывода в Lean нужны от одной до шестнадцати реализаций")
    for m in models:
        u, v, b, t, d = [
            render(e, coords)
            for e in (m.mean + m.diagonal, m.mean - m.diagonal, m.coupling, trace, det)
        ]
        proof.claim(
            f"∀ {names} : ℝ, {u}+{v}={t} ∧\n    {u}*{v}-{b}^2={d}",
            "intro " + names + "\n  constructor <;> ring",
        )


def linear(row):
    return (
        "("
        + (
            " + ".join(f"{_real(sp.Rational(c))}*p{i}" for i, c in enumerate(row) if sp.Rational(c))
            or "0"
        )
        + ")"
    )


def relations(proof, power):
    design = power["design"]
    n = len(next(iter(design.values())))
    args = " ".join(f"p{i}" for i in range(n))
    for key, res in power["targets"].items():
        if res["status"] != "predicted":
            continue
        rhs = " + ".join(
            f"{_real(sp.Rational(v))}*{linear(design[k])}" for k, v in res["coefficients"].items()
        )
        proof.claim(f"∀ {args} : ℝ, {linear(design[key])} = {rhs or '0'}", f"intro {args}\n  ring")
    balance = power["balance"]
    if balance:
        terms = []
        for name, w in balance["multiplicities"].items():
            left = linear(design[name + ".a"])
            right = linear(design.get(name + ".b", []))
            terms.append(f"{_real(sp.Rational(w))}*({left}-{right})")
        i = balance["id"]
        check(type(i) is int and 0 <= i < n)
        proof.claim(
            f"∀ {args} : ℝ, {' + '.join(terms)} = {_real(sp.Rational(balance['factor']))}*p{i}",
            f"intro {args}\n  ring",
        )


def certificate(report):
    proof = Proof()
    spec = report["spectrum"] if "parent" in report["input"] else report["input"]["spectrum"]
    realization(proof, spec)
    if "power" in report:
        relations(proof, report["power"])
    return (
        "-- Polynomial realizations and projected powers, conditional on the mode assignments.\n"
        "-- Classification, matching intervals and scattering numerics are external.\n"
        "import PhysicsCAS.Channels\n"
        + proof.finish().split("import PhysicsCAS\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
