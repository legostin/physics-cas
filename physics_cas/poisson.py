"""Discover Poisson relations from conserved polynomials in mechanical variables."""

from dataclasses import dataclass
from itertools import combinations, combinations_with_replacement

import sympy as sp

from .discover import Search, normal_form, residual
from .model import Model, axes, m, rho, vx, vy, x, y

H = sp.Symbol("H")


def _dx(expr, q):
    """Configuration derivative along the graph rho = 1/sqrt(x²+y²)."""
    return expr.diff(q) - q * rho**3 * expr.diff(rho)


def _field(model: Model):
    """Accept a locally conservative position force plus a skew velocity term."""
    directions = axes(model.force)
    static = {v: 0 for _, v, _ in directions}
    offset = [normal_form(f.xreplace(static)) for _, _, f in directions]
    beta = sp.S.Zero
    if len(directions) == 2:
        beta = normal_form(directions[0][2].diff(vy))
        if beta.has(vx, vy) or normal_form(_dx(offset[0], y) - _dx(offset[1], x)) != 0:
            raise ValueError(
                "Для скобок нужен потенциальный вклад и магнитная сила вида B(q)·(vy,−vx)."
            )
    for (_, _, f), f0, factor in zip(directions, offset, (vy, -vx)):
        if normal_form(f - f0 - beta * factor) != 0:
            raise ValueError("Сила не допускает выбранную гамильтонову модель со скобкой Пуассона.")
    return offset, beta


def raw_bracket(model, f, g, beta):
    out = sum(_dx(f, q) * g.diff(v) - _dx(g, q) * f.diff(v) for q, v, _ in axes(model.force))
    if beta != 0:
        out += beta * (f.diff(vx) * g.diff(vy) - f.diff(vy) * g.diff(vx)) / m
    return sp.expand(out / m)


def _bracket(model, f, g, beta):
    return normal_form(raw_bracket(model, f, g, beta))


def bracket(model: Model, f: sp.Expr, g: sp.Expr) -> sp.Expr:
    """Poisson bracket of two observables written in the model's velocities."""
    _, beta = _field(model)
    return _bracket(model, f, g, beta)


def _coordinates(state, columns, target):
    """Solve for constant-in-phase-space coefficients of polynomial vectors."""
    rows, entries = {}, {}
    for j, col in enumerate([*columns, target]):
        for i, expr in enumerate(col):
            for powers, coeff in sp.Poly(normal_form(expr), *state).as_dict().items():
                entries[rows.setdefault((i, powers), len(rows)), j] = coeff
    n = len(columns)
    matrix = sp.SparseMatrix(len(rows), n + 1, entries)
    reduced, pivots = matrix.to_DM().rref()
    if n in pivots:
        return None
    mat = reduced.to_Matrix()
    result = [sp.S.Zero] * n
    for i, j in enumerate(pivots):
        result[j] = mat[i, n]
    return result


def _represent(model, observations, polynomials, target):
    """Return a symbolic formula and independently check it by substitution."""
    values = [expr.xreplace(observations) for expr in polynomials]
    sol = _coordinates(model.state, [(v,) for v in values], (target,))
    if sol is None:
        return None
    expr = sp.factor(sum(c * t for c, t in zip(sol, polynomials)))
    if normal_form(sp.cancel(expr.xreplace(observations) - target)) != 0:
        raise ArithmeticError("Скобка не прошла повторную подстановку.")
    return expr


def _hamiltonian(model, integrals, offset):
    """Recover H from its equations of motion, fixing the additive constant to zero."""

    def gradient(f):
        return tuple(z for q, v, _ in axes(model.force) for z in (_dx(f, q), f.diff(v)))

    target = tuple(
        z for (_, v, _), force in zip(axes(model.force), offset) for z in (-force, m * v)
    )
    sol = _coordinates(model.state, [gradient(f) for f in integrals.values()], target)
    if sol is None:
        return None
    expression = sp.factor(sum(c * s for s, c in zip(integrals, sol)))
    actual = expression.xreplace(integrals)
    if any(normal_form(a - b) != 0 for a, b in zip(gradient(actual), target)):
        raise ArithmeticError("Не выполнены уравнения Гамильтона.")
    return expression


def _products(symbols):
    return [a * b for a, b in combinations_with_replacement(symbols, 2)]


def _generators(model, integrals, hamiltonian):
    values, relations = {}, {}
    if hamiltonian is not None:
        values[H] = hamiltonian.xreplace(integrals)
    # Keep the already reduced names available for products, so powers of
    # higher degree are also recognized without a large monomial expansion.
    for name, expr in integrals.items():
        terms = [sp.S.One, *values, *_products(values)]
        formula = _represent(model, values, terms, expr)
        if formula is not None:
            relations[name] = sp.factor(formula.xreplace(relations))
        values[name] = expr
    return tuple(s for s in integrals if s not in relations), values, relations


@dataclass(frozen=True)
class Algebra:
    field: sp.Expr
    hamiltonian: sp.Expr | None
    generators: tuple
    relations: dict
    brackets: dict
    unreduced: dict
    closure: str
    cyclic: dict | None
    nonzero: tuple


def _classify(coefficients):
    """Classify a cyclic 3D real bracket when signs depend on one monomial scale."""
    # [X,Y]=aZ, [Y,Z]=bX, [Z,X]=cY. The diagonal of the Killing form is
    # (-2ac, -2ab, -2bc). A zero coefficient gives a contraction.
    variables = set().union(*(c.free_symbols for c in coefficients)) - {m}
    if len(variables) > 1:
        return {}
    variable = next(iter(variables), None)
    for coeff in coefficients:
        # Signs are constant on either side of zero only under this restriction.
        for part in sp.cancel(coeff).as_numer_denom():
            if len(sp.Poly(part, m, *variables, domain=sp.QQ).terms()) != 1:
                return {}
    cases = {}
    for sign in (-1, 0, 1) if variable else (1,):
        subs = {m: 1}
        if variable:
            subs[variable] = sign
        numbers = [c.subs(subs) for c in coefficients]
        if any(n.is_real is not True or n.is_zero is None for n in numbers):
            continue
        signs = [sp.sign(n) for n in numbers if n != 0]
        if len(signs) == 3:
            kind = "so(3)" if len(set(signs)) == 1 else "so(2,1)"
        elif len(signs) == 2:
            kind = "iso(2)" if len(set(signs)) == 1 else "iso(1,1)"
        else:
            kind = "heisenberg" if signs else "abelian"
        key = f"{variable} { {-1: '<', 0: '=', 1: '>'}[sign] } 0" if variable else "all"
        cases[key] = kind
    return cases


def _cyclic(model, symbols, table, observations):
    """Detect a cyclic three-generator algebra up to translation by central terms."""
    if len(symbols) != 3:
        return None
    u, v, w = symbols
    coeffs, shifts = [], {}
    for expr, z in ((table[u, v], w), (table[v, w], u), (-table[u, w], v)):
        coefficient = sp.factor(expr.diff(z))
        constant = sp.factor(expr - coefficient * z)
        if coefficient.has(*symbols) or constant.has(*symbols) or (not coefficient and constant):
            return None
        offset = sp.cancel(constant / coefficient) if constant else sp.S.Zero
        # Avoid singular coordinate changes at special parameter values.
        if offset.as_numer_denom()[1].free_symbols - {m}:
            return None
        shifts[z] = z + offset
        coeffs.append(coefficient)
    a, b, c = coeffs
    casimir = sp.expand(b * shifts[u] ** 2 + c * shifts[v] ** 2 + a * shifts[w] ** 2)
    central_terms = [sp.S.One, H, H**2] if H in observations else [sp.S.One]
    value = _represent(model, observations, central_terms, casimir.xreplace(observations))
    return {
        "basis": tuple(shifts[s] for s in symbols),
        "coefficients": tuple(coeffs),
        "killing_diagonal": tuple(sp.factor(t) for t in (-2 * a * c, -2 * a * b, -2 * b * c)),
        "casimir": casimir,
        "casimir_value": value,
        "real_forms": _classify(coeffs),
    }


def analyze_poisson(model: Model, result: Search) -> Algebra:
    """Compute a bounded presentation and check it in the original phase space."""
    offset, beta = _field(model)
    if not result.invariants:
        raise ValueError("Нет найденных интегралов для вычисления скобок.")
    integrals = {sp.Symbol(f"I{i}"): f for i, f in enumerate(result.invariants, 1)}
    hamiltonian = _hamiltonian(model, integrals, offset)
    generators, values, relations = _generators(model, integrals, hamiltonian)
    if hamiltonian is not None and any(
        _bracket(model, values[H], f, beta) != 0 for f in integrals.values()
    ):
        raise ArithmeticError("Гамильтониан не коммутирует со всеми интегралами.")
    central = [H] if hamiltonian is not None else []
    terms = [sp.S.One, *central, *generators]
    if central:
        terms.extend([H**2, *(H * s for s in generators)])
    quadratic = _products(generators)
    table, raw, missing = {}, {}, {}
    closure = "abelian"
    for i, j in combinations(generators, 2):
        actual = _bracket(model, values[i], values[j], beta)
        raw[i, j] = actual
        if residual(model.force, actual) != 0:
            raise ArithmeticError("Скобка не сохраняется в исходной динамике.")
        if not actual:
            table[i, j] = sp.S.Zero
            continue
        expr = _represent(model, values, terms, actual)
        if expr is None:
            expr = _represent(model, values, terms + quadratic, actual)
            if expr is None:
                missing[i, j] = actual
                continue
            closure = "quadratic"
        elif closure == "abelian":
            closure = "linear"
        table[i, j] = expr
    if missing:
        closure = "unresolved"
    # Recompute Jacobi in phase space, even if closure in the chosen basis failed.
    for i, j, k in combinations(generators, 3):
        jacobi = (
            _bracket(model, values[i], raw[j, k], beta)
            - _bracket(model, values[j], raw[i, k], beta)
            + _bracket(model, values[k], raw[i, j], beta)
        )
        if normal_form(jacobi) != 0:
            raise ArithmeticError("Нарушено тождество Якоби.")
    cyclic = _cyclic(model, generators, table, values) if closure == "linear" else None
    if closure == "linear" and cyclic is None:
        origin = dict.fromkeys(generators, sp.S.Zero)
        if any(f.xreplace(origin) != 0 for f in table.values()):
            closure = "affine"
    formulas = [*relations.values(), *table.values()]
    if hamiltonian is not None:
        formulas.append(hamiltonian)
    nonzero = set()
    for expr in formulas:
        for factor, _ in sp.factor_list(sp.cancel(expr).as_numer_denom()[1])[1]:
            if factor != m:
                nonzero.add(factor)
    return Algebra(
        beta,
        hamiltonian,
        generators,
        relations,
        table,
        missing,
        closure,
        cyclic,
        tuple(sorted(nonzero, key=str)),
    )


def report(algebra: Algebra):
    """Machine-readable results keep pointwise relations separate from classification."""
    data = {
        "field": str(algebra.field),
        "hamiltonian": str(algebra.hamiltonian) if algebra.hamiltonian is not None else None,
        "generators": list(map(str, algebra.generators)),
        "relations": {str(s): str(expr) for s, expr in algebra.relations.items()},
        "nonzero": list(map(str, algebra.nonzero)),
        "closure": algebra.closure,
        "brackets": [
            {"left": str(i), "right": str(j), "expression": str(expr)}
            for (i, j), expr in algebra.brackets.items()
        ],
        "unresolved": [
            {"left": str(i), "right": str(j), "in_velocities": str(expr)}
            for (i, j), expr in algebra.unreduced.items()
        ],
        "classification_status": "SYMBOLIC",
        "identities_status": "SYMBOLIC",
    }
    if algebra.cyclic:
        data["cyclic"] = {
            key: list(map(str, value))
            if isinstance(value, tuple)
            else (str(value) if isinstance(value, sp.Expr) else value)
            for key, value in algebra.cyclic.items()
        }
    return data
