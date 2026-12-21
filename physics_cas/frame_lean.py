"""Algebraic Lean witnesses for the local frame tests. No input source is executed."""

import sympy as sp

from .frame_maps import leading, t, x

THEOREM = "Generated.frames"


def render(f):
    f = sp.sympify(f)
    if f.is_Rational:
        return f"({f} : ℝ)"
    if f in (x, t):
        return str(f)
    if f.is_Add or f.is_Mul:
        return "(" + (" + " if f.is_Add else " * ").join(map(render, f.args)) + ")"
    if f.is_Pow and f.exp.is_Integer and f.exp >= 0:
        return f"({render(f.base)} ^ {f.exp})"
    raise ValueError("Сертификат требует рационального полинома")


def bezout(R, D):
    """Clear a univariate Bézout identity over Q(x)[t]."""
    a, b, h = sp.gcdex(R, D, t)
    if h != 1:
        raise ArithmeticError("Нет взаимной простоты ограничений ветви")
    a, b = sp.cancel(a), sp.cancel(b)
    c = sp.lcm([p.as_numer_denom()[1] for p in (a, b)])
    A, B = sp.cancel(a * c), sp.cancel(b * c)
    if sp.expand(R * A + D * B - c) != 0:
        raise ArithmeticError("Неверная комбинация ограничений")
    k, _ = leading(c)
    return A, B, k, sp.cancel(c / x**k)


def eliminate(R, D):
    A, B, k, p = bezout(R, D)
    statement = f"""∃ δ : ℝ, 0 < δ ∧ ∀ x t : ℝ, |x| < δ → x ≠ 0 →
      {render(R)} = 0 → {render(D)} ≠ 0"""
    proof = f"""  refine PhysicsCAS.Frames.isolated (fun x t => {render(R)})
    (fun x t => {render(D)}) (fun x => {render(p)}) {k}
    (by fun_prop) (by norm_num) ?_
  intro x t h₁ h₂
  linear_combination {render(A)} * h₁ + {render(B)} * h₂"""
    return statement, proof


def obstruction(n, a, b, c, d):
    statement = f"""∀ P Q : ℝ[X], IsCoprime P Q →
    (C {render(a)} * P^{n} + C {render(b)} * Q^{n}) *
      (derivative P * Q - P * derivative Q)^2 =
      (C {render(c)} * P^{n} + C {render(d)} * Q^{n}) * (P * Q)^2 →
    P = C (P.coeff 0) ∧ Q = C (Q.coeff 0)"""
    proof = f"""  intro P Q h e
  exact PhysicsCAS.Frames.constantRatio P Q h {n - 1} {render(a)} {render(b)}
    (by norm_num) (by norm_num) _ e"""
    return statement, proof


def homogeneous(coeffs, f, g):
    k = len(coeffs) - 1
    return sum(c * f**i * g ** (k - i) for i, c in enumerate(coeffs))


def metric_identity(theory):
    # Verify J = K/B + (D-1)/(D-2) (B'/B)^2 across rational denominators.
    n, d = theory.B.as_numer_denom()
    k, h = theory.K.as_numer_denom()
    u, v = theory.metric.as_numer_denom()
    c = sp.Rational(theory.dimension - 1, theory.dimension - 2)
    det = n.diff(x) * d - n * d.diff(x)
    rhs = k * n * d**3 + c * h * det**2
    return (
        f"∀ x : ℝ, {render(u)} * {render(h * n**2 * d**2)} = {render(v)} * {render(rhs)}",
        "  intro x\n  ring",
    )


def leading_claim(f):
    base = f.subs(x, 0)
    n, d = f.as_numer_denom()
    k, c = leading(sp.cancel(f - base))
    if k is None:
        return f"∀ x : ℝ, {render(n)} = {render(base)} * {render(d)}", "  intro x\n  ring"
    rest = sp.cancel((n - base * d - x**k * c * d) / x ** (k + 1))
    claim = (
        f"∀ x : ℝ, {render(n)} - {render(base)} * {render(d)} = "
        f"x^{k} * ({render(c)} * {render(d)} + x * {render(rest)})"
    )
    return claim, "  intro x\n  ring"


def distance_identity(theory):
    primitive = theory.distance
    if primitive.algebraic:
        n, d = primitive.solution.as_numer_denom()
        a, b = theory.metric.as_numer_denom()
        lhs = 2 * a * b * (n.diff(x) * d - n * d.diff(x)) + (a.diff(x) * b - a * b.diff(x)) * n * d
        return f"∀ x : ℝ, {render(lhs)} = {render(2 * a * b * d**2)}", "  intro x\n  ring"
    selected = [i for i, w in enumerate(primitive.witness) if w]
    rows = []
    for i in selected:
        terms = [f"{render(v)} * r{k}" for k, v in enumerate(primitive.matrix.row(i)) if v]
        lhs = " + ".join(terms) or "(0 : ℝ)"
        rows.append(f"({lhs} = {render(primitive.target[i])})")
    names = " ".join(f"r{k}" for k in range(primitive.matrix.cols))
    claim = f"∀ {names} : ℝ, " + " → ".join([*rows, "False"])
    assumptions = " ".join(f"h{i}" for i in selected)
    return (
        claim,
        f"  intro {names} {assumptions}\n  linarith only [{', '.join(f'h{i}' for i in selected)}]",
    )


def identities(theory):
    # Check the log-slope equation after clearing the denominators, using
    # the two rational profiles U = u/v and L = f/g.
    yield metric_identity(theory)
    yield distance_identity(theory)
    for key, r in theory.differential.items():
        if not r.denominator:
            continue
        u, v = theory.powers[key].as_numer_denom()
        f, g = r.rate.as_numer_denom()
        j, h = theory.metric.as_numer_denom()
        det = u.diff(x) * v - u * v.diff(x)
        yield (
            (
                f"∀ x : ℝ, {render(f)} * {render(theory.degree**2 * j * u**2 * v**2)} = "
                f"{render(g)} * {render(h * det**2)}"
            ),
            "  intro x\n  ring",
        )
        a = homogeneous(r.denominator, f, g)
        b = homogeneous(r.numerator, f, g)
        yield f"∀ x : ℝ, {render(u)} * {render(a)} = {render(v)} * {render(b)}", "  intro x\n  ring"
        if r.coprime_test:
            yield obstruction(
                theory.degree, -r.denominator[1], r.numerator[1], r.denominator[0], -r.numerator[0]
            )


def witness(a, b, branch):
    e = branch.evidence
    if branch.test in {"order", "slope", "value"}:
        for model in (a, b):
            yield leading_claim(model.powers[branch.channel])
    if branch.test == "incompatible":
        yield eliminate(e["branch"], e[branch.channel])
    elif branch.test == "algebraic":
        for key in ("gauge", "energy", "kinetic"):
            if key in e:
                yield (
                    f"∀ x t : ℝ, {render(e[key])} = {render(e['branch'])} * {render(e[key + '_quotient'])}",
                    "  intro x t\n  ring",
                )
    elif branch.test == "quadrature":
        for key, u in a.powers.items():
            for f in (u, b.powers[key]):
                n, d = f.as_numer_denom()
                yield f"∀ x : ℝ, {render(n)} = {render(d)} * {render(e[key])}", "  intro x\n  ring"
    elif branch.test == "value":
        yield f"{render(e['left'])} ≠ {render(e['right'])}", "  norm_num"
    elif branch.test == "order":
        smaller = (
            "left"
            if e["right_order"] is None
            or (e["left_order"] is not None and e["left_order"] < e["right_order"])
            else "right"
        )
        yield f"{render(e[smaller])} ≠ 0", "  norm_num"
    elif branch.test == "sign":
        yield f"{render(e['left'])} * {render(e['oriented_right'])} < 0", "  norm_num"
    elif branch.test == "slope":
        v = e["right"] * branch.sign ** e["order"]
        if e["left"] * v < 0:
            yield f"{render(e['left'])} * {render(v)} < 0", "  norm_num"
        else:
            yield (
                f"{render(e['left'])}^2 ≠ {render(v)}^2 * {render(e['squared_slope'])}^{e['order']}",
                "  norm_num",
            )
    else:
        raise ValueError("Неизвестное условие сравнения")


def generate(results):
    unique = {}
    for a, b, result in results:
        for model in (a, b):
            for claim, proof in identities(model):
                unique[claim] = proof
        for branch in result.branches:
            for claim, proof in witness(a, b, branch):
                unique[claim] = proof
    if not unique:
        raise ValueError("Нет результатов для проверки")
    defs = []
    claims = []
    labels = []
    for i, (claim, proof) in enumerate(unique.items()):
        labels.append(f"check{i}")
        defs.append(f"private theorem check{i} : {claim} := by\n{proof}")
        claims.append("(" + claim + ")")
    body = labels[0] if len(labels) == 1 else "⟨" + ", ".join(labels) + "⟩"
    return f"""-- Algebraic checks of reduced frame constraints.
-- Tensor transformations, branch selection and analytic continuation are external.
import PhysicsCAS.Frames

open Polynomial
namespace Generated
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

{(chr(10) * 2).join(defs)}

theorem frames :
    {(" ∧" + chr(10) + "    ").join(claims)} :=
  {body}

end Generated
#print axioms {THEOREM}
"""
