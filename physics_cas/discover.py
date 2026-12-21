"""First integrals via the nullspace of the Lie derivative on a polynomial basis."""

from dataclasses import dataclass
from itertools import combinations_with_replacement

import sympy as sp

from .model import (
    RADIUS_CONSTRAINT,
    RADIUS_RATE,
    Force,
    Model,
    axes,
    m,
    rho,
    vx,
    vy,
    x,
    y,
)


@dataclass(frozen=True)
class Search:
    degree: int
    monomials: int
    invariants: tuple[sp.Expr, ...]
    # The proof always uses the original velocities. Keep the search coordinates
    # separately when the polynomial variables were momenta.
    momentum_basis: tuple[sp.Expr, ...] = ()

    @property
    def nullity(self) -> int:
        return len(self.invariants)

    @property
    def invariant(self) -> sp.Expr | None:
        """Lowest-degree representative for callers that only need one integral."""
        return self.invariants[0] if self.invariants else None


def normal_form(expr: sp.Expr) -> sp.Expr:
    """Independent check by polynomial division, without using the sparse assembler."""
    if not expr.has(rho):
        return sp.expand(expr)
    return sp.reduced(expr, [RADIUS_CONSTRAINT], x, y, vx, vy, rho)[1]


def raw_residual(force: Force, expr: sp.Expr):
    """m times the total time derivative before imposing the radius constraint."""
    rate = sum(m * u * expr.diff(q) + f * expr.diff(u) for q, u, f in axes(force))
    return sp.expand(rate + m * RADIUS_RATE * expr.diff(rho))


def residual(force: Force, expr: sp.Expr):
    """m times the total time derivative on physical states."""
    return normal_form(raw_residual(force, expr))


def _primitive(expr, variables, parameters):
    """Drop common factors in Z[parameters], then fix only the overall sign."""
    expr = sp.expand(expr)
    denom = sp.lcm([term.as_coeff_Mul()[0].q for term in sp.Add.make_args(expr)])
    poly = sp.Poly(denom * expr, *reversed(variables), domain=sp.ZZ[m, *parameters])
    _, primitive = poly.primitive()
    sign = sp.Poly(primitive.LC(), m, *parameters).LC()
    return primitive.as_expr() if sign > 0 else -primitive.as_expr()


def momentum_map(model: Model) -> dict[sp.Symbol, sp.Expr]:
    """Map each Cartesian momentum variable to its value along the trajectory."""
    result = {sp.Symbol("p" + str(u)[1:]): m * u for _, u, _ in axes(model.force)}
    if result.keys() & model.parameters.keys():
        raise ValueError("Имя коэффициента совпадает с обозначением импульса.")
    return result


def _reduce_power(powers):
    """Normal monomials omit x²ρ². Replace each such factor by 1 − y²ρ²."""
    if len(powers) != 5 or min(powers[0], powers[-1]) < 2:
        yield powers, 1
        return
    i, j, a, b, c = powers
    # The second summand still contains rho², so it may need further
    # reduction even if all original pairs of rho were used (e.g. x⁴ρ³).
    yield from _reduce_power((i - 2, j, a, b, c - 2))
    for power, coeff in _reduce_power((i - 2, j + 2, a, b, c)):
        yield power, -coeff


@dataclass(frozen=True)
class Operator:
    variables: tuple[sp.Symbol, ...]
    terms: tuple[sp.Expr, ...]
    row_powers: tuple[tuple[int, ...], ...]
    matrix: sp.SparseMatrix


def operator(model: Model, *, momenta: bool = False) -> Operator:
    """Compile the vector field once, then differentiate via exponent shifts."""
    state = tuple(model.state)
    momenta_to_state = momentum_map(model) if momenta else {}
    velocities = [u for _, u, _ in axes(model.force)]
    substitution = dict(zip(velocities, momenta_to_state)) if momenta else {}
    variables = tuple(substitution.get(s, s) for s in state)
    rates = {}
    for q, u, f in axes(model.force):
        rates[q], rates[u] = m * u, f
    if model.inverse_radius:
        rates[rho] = m * RADIUS_RATE
    shifts = []
    for i, s in enumerate(state):
        shifts.append(
            [
                (tuple(e - int(h == i) for h, e in enumerate(power)), coeff)
                for power, coeff in sp.Poly(rates[s], *state).as_dict().items()
            ]
        )
    terms, rows, entries = [], {}, {}
    for d in range(1, model.degree + 1):
        for factors in combinations_with_replacement(reversed(range(len(state))), d):
            powers = tuple(factors.count(i) for i in range(len(state)))
            if model.inverse_radius and min(powers[0], powers[-1]) >= 2:
                continue
            column = len(terms)
            terms.append(sp.prod(variables[i] for i in factors))
            # Pull back the trial monomial through p_i = m v_i before solving.
            scale = m ** sum(powers[state.index(u)] for u in substitution) if momenta else 1
            for i, exponent in enumerate(powers):
                if not exponent:
                    continue
                for shift, coeff in shifts[i]:
                    image = tuple(a + b for a, b in zip(powers, shift))
                    for monomial, weight in _reduce_power(image):
                        key = rows.setdefault(monomial, len(rows)), column
                        entries[key] = entries.get(key, 0) + exponent * weight * scale * coeff
    return Operator(
        variables, tuple(terms), tuple(rows), sp.SparseMatrix(len(rows), len(terms), entries)
    )


def discover(model: Model, *, momenta: bool = False) -> Search:
    """Basis modulo constants, over the rational function field of the parameters."""
    return solve_operator(model, operator(model, momenta=momenta), momenta=momenta)


def solve_operator(model: Model, system: Operator, *, momenta: bool = False) -> Search:
    variables, terms = system.variables, system.terms
    momenta_to_state = momentum_map(model) if momenta else {}
    basis = system.matrix.to_DM().nullspace().to_Matrix()
    parameters = sorted(model.parameters, key=str)
    polynomials = [
        _primitive(sum(c * t for c, t in zip(row, terms) if c), variables, parameters)
        for row in basis.tolist()
    ]
    polynomials.sort(key=lambda p: sp.Poly(p, *variables).total_degree())
    # In the quotient by the radius relation, products may reduce in degree.
    # Keep the exact elimination basis in this case.
    if polynomials and not model.inverse_radius:
        first = polynomials[0]
        d = sp.Poly(first, *variables).total_degree()
        if len(polynomials) == model.degree // d:
            polynomials = [first**i for i in range(1, len(polynomials) + 1)]
        else:
            powers = {sp.expand(first**i): first**i for i in range(2, model.degree // d + 1)}
            polynomials = [powers.get(sp.expand(expr), expr) for expr in polynomials]
    invariants = tuple(expr.xreplace(momenta_to_state) for expr in polynomials)
    for expr in invariants:
        if residual(model.force, expr) != 0:
            raise ArithmeticError("Ненулевой остаток после подстановки результата поиска.")
        model.dimension_of(expr)
    return Search(model.degree, len(terms), invariants, tuple(polynomials) if momenta else ())
