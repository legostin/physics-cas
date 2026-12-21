"""Exact rank jumps in a single force coefficient and independence on phase space."""

from dataclasses import dataclass, replace

import sympy as sp

from .discover import Search, discover, normal_form, operator, solve_operator
from .model import Model, axes, m, rho, x, y


def parameter_shifts(model: Model) -> tuple[dict[sp.Symbol, sp.Expr], ...]:
    """Constant shifts that preserve the entire force, for linear input coefficients.

    Different Cartesian components occupy different rows. Compare only quantities
    of like dimension and use the same physical radius constraint as discovery.
    """
    groups = {}
    for p, dim in model.parameters.items():
        groups.setdefault(dim, []).append(p)
    components = [normal_form(f) for _, _, f in axes(model.force)]
    shifts = []
    for params in groups.values():
        rows, entries = {}, {}
        for i, f in enumerate(components):
            for j, p in enumerate(params):
                derivative = sp.Poly(f.diff(p), *model.state, domain=sp.QQ)
                for power, coeff in derivative.as_dict().items():
                    entries[rows.setdefault((i, power), len(rows)), j] = coeff
        for vector in sp.SparseMatrix(len(rows), len(params), entries).nullspace():
            shifts.append({p: c for p, c in zip(params, vector) if c})
    return tuple(shifts)


def independent_indices(model: Model, found: Search) -> tuple[int, ...]:
    """Pick independent differentials via exact minors on the physical state space."""
    variables = tuple(s for s in model.state if s != rho)
    rows, columns, selected = [], [], []
    for index, expr in enumerate(found.invariants):
        # Pull back d(rho) along the graph rho = 1/r before testing minors.
        row = [
            expr.diff(s) - (s * rho**3 * expr.diff(rho) if s in (x, y) else 0) for s in variables
        ]
        for j in range(len(variables)):
            if j in columns:
                continue
            minor = sp.Matrix(rows + [row])[:, columns + [j]]
            if normal_form(minor.det(method="domain-ge")) != 0:
                selected.append(index)
                columns.append(j)
                rows.append(row)
                break
        # At regular points all first integrals annihilate the flow vector.
        if len(selected) == len(variables) - 1:
            break
    return tuple(selected)


@dataclass(frozen=True)
class Branch:
    value: sp.Expr
    model: Model
    result: Search


@dataclass(frozen=True)
class Family:
    parameter: sp.Symbol
    generic: Search
    rows: tuple[int, ...]
    columns: tuple[int, ...]
    minor: sp.Expr
    branches: tuple[Branch, ...]
    rejected: tuple[sp.Expr, ...]
    unresolved: tuple[sp.Expr, ...]


def _witness(matrix, rank, symbols):
    """A rank drop must annihilate every generic maximal minor, hence this one."""
    if not rank:
        return (), (), sp.S.One
    # Exact integer probes only choose indices. A bad probe cannot hide a
    # branch: the required rank has already been computed over the full field.
    for offset in (1, 4, 9, None):
        if offset is None:
            trial = matrix.to_DM()
        else:
            sample = {p: sp.Integer(i + offset) for i, p in enumerate(symbols)}
            trial = matrix.xreplace(sample).to_DM()
        columns = trial.rref_den()[2]
        if len(columns) != rank:
            continue
        rows = trial.transpose().rref_den()[2]
        minor = matrix.extract(rows, columns).det(method="domain-ge")
        if minor != 0:
            return rows, columns, sp.factor(minor)
    raise ArithmeticError("Не найден ненулевой минор ожидаемого ранга.")


def specialize(model: Model, parameter: sp.Symbol, value: sp.Expr) -> Model:
    """Specialize the equations themselves, keeping the original search space."""
    if value != 0:
        model.check(value, model.parameters[parameter])
    components = [sp.expand(f.subs(parameter, value)) for _, _, f in axes(model.force)]
    force = components[0] if len(components) == 1 else tuple(components)
    used = set().union(*(f.free_symbols for f in components))
    params = {p: d for p, d in model.parameters.items() if p in used}
    return replace(model, force=force, parameters=params, values={})


def analyze(model: Model, name: str, *, momenta: bool = False) -> Family:
    """Find exceptional values over generic remaining coefficients.

    Only polynomial substitutions with rational numeric coefficients are emitted.
    Unhandled factors are reported, never interpreted as absence of solutions.
    """
    p = sp.Symbol(name)
    if p not in model.parameters:
        raise ValueError(f"В силе нет коэффициента {name!r} для варьирования.")
    system = operator(model, momenta=momenta)
    generic = solve_operator(model, system, momenta=momenta)
    rank = generic.monomials - generic.nullity
    symbols = (m, *model.parameters)
    rows, columns, minor = _witness(system.matrix, rank, symbols)
    roots, unresolved = set(), []
    for factor, _ in sp.factor_list(minor, *symbols)[1]:
        if not factor.has(p):
            continue
        poly = sp.Poly(factor, p)
        if poly.degree() != 1 or not poly.LC().is_Rational:
            unresolved.append(factor)
            continue
        roots.add(sp.expand(-poly.TC() / poly.LC()))
    branches, rejected = [], []
    for value in sorted(roots, key=sp.default_sort_key):
        case = specialize(model, p, value)
        # A vanishing minor is only a necessary condition. Rebuild the full
        # kernel instead of specializing a potentially degenerate generic basis.
        result = discover(case, momenta=momenta)
        if result.nullity > generic.nullity:
            branches.append(Branch(value, case, result))
        else:
            rejected.append(value)
    return Family(
        p, generic, rows, columns, minor, tuple(branches), tuple(rejected), tuple(unresolved)
    )


def rank_candidates(flow, degree, extra, parameter, parameters):
    """Necessary rank-drop factors of a lab operator over generic parameters."""
    if not any(e.has(parameter) for e in flow.rates):
        raise ValueError("В динамике нет выбранного параметра")
    if any(e.has(parameter) for e in extra):
        raise ValueError("Для vary требуется базис, не зависящий от параметра")
    if any(e.as_numer_denom()[1].has(parameter) for e in flow.rates):
        raise ValueError("Для vary требуется полиномиальная зависимость от параметра")
    _, _, matrix = flow.operator(degree, extra)
    rank = matrix.to_DM().rank()
    rows, columns, minor = _witness(matrix, rank, parameters)
    roots = set()
    unresolved = []
    for factor, _ in sp.factor_list(minor, *parameters)[1]:
        if not factor.has(parameter):
            continue
        poly = sp.Poly(factor, parameter)
        if poly.degree() != 1 or not poly.LC().is_Rational:
            unresolved.append(str(factor))
        else:
            roots.add(sp.expand(-poly.TC() / poly.LC()))
    return sorted(roots, key=sp.default_sort_key), {
        "parameter": str(parameter),
        "generic_rank": rank,
        "minor": str(minor),
        "rows": list(rows),
        "columns": list(columns),
        "unresolved": unresolved,
        "rejected": [],
        "branches": [],
    }
