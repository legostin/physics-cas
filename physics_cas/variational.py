"""Autonomous Euler–Lagrange systems, inverse actions and point symmetries."""

from dataclasses import dataclass
from functools import cached_property
from itertools import combinations

import sympy as sp

from .identities import Flow, State, Unresolved, fit, monomials, primitive_kernel


def _split(state):
    n = len(state.variables) // 2
    if len(state.variables) != 2 * n:
        raise ValueError("Состояние должно состоять из координат и скоростей")
    q, v = state.variables[:n], state.variables[n:]
    if state.radius2 is not None and not state.radius2.free_symbols <= set(q):
        raise ValueError("Радиус допустим только по координатам")
    return q, v


def _linear(coefficients, terms):
    return sum((a * b for a, b in zip(coefficients, terms, strict=True)), sp.S.Zero)


def _unknowns(values):
    return tuple(sp.Dummy(f"c{i}") for i in range(len(values)))


def _independent(state, terms):
    # Factor out parameter-only constants, including additive shifts.
    cs = _unknowns(terms)
    c = sp.Dummy("constant")
    M, _ = state.matrix([_linear(cs, terms) + c], (*cs, c), radial_first=True)
    if M.to_DM().rank() != len(terms) + 1:
        raise ValueError("Зависимые функции с учётом констант в вариационном базисе")


@dataclass(frozen=True)
class Action:
    """An autonomous first-order Lagrangian on (q, v), in a regular chart."""

    state: State
    lagrangian: sp.Expr

    def __post_init__(self):
        _split(self.state)
        value = sp.sympify(self.lagrangian)
        if value.has(sp.Float, sp.oo, -sp.oo, sp.zoo, sp.nan):
            raise ValueError("Нужен точный конечный лагранжиан")
        object.__setattr__(self, "lagrangian", value)

    @cached_property
    def q(self):
        return _split(self.state)[0]

    @cached_property
    def v(self):
        return _split(self.state)[1]

    @cached_property
    def momentum(self):
        return sp.ImmutableMatrix([self.lagrangian.diff(u) for u in self.v])

    @cached_property
    def gradient(self):
        return sp.ImmutableMatrix([self.lagrangian.diff(x) for x in self.q])

    @cached_property
    def hessian(self):
        return self.momentum.jacobian(self.v)

    @cached_property
    def determinant(self):
        return sp.factor(self.hessian.det(method="domain-ge"))

    @cached_property
    def force(self):
        # d/dt p - ∂q L = W a - force for arbitrary accelerations.
        return self.gradient - self.momentum.jacobian(self.q) * sp.ImmutableMatrix(self.v)

    def residual(self, accelerations):
        return self.hessian * sp.ImmutableMatrix(accelerations) - self.force

    @cached_property
    def flow(self):
        if self.state.zero(self.determinant):
            raise ValueError("Вырожденный лагранжиан не задаёт однозначных ускорений")
        acc = self.hessian.inv(method="DM") * self.force
        rates = tuple(self.state.reduce(a) for a in acc)
        if any(not self.state.zero(e) for e in self.residual(rates)):
            raise ArithmeticError("Не пройдена проверка уравнений Эйлера — Лагранжа")
        return Flow(self.state, self.v + rates)

    @cached_property
    def energy(self):
        value = _linear(self.v, self.momentum) - self.lagrangian
        if self.state.radius2 is None:
            return sp.factor_terms(sp.expand_mul(value))
        key = sp.Dummy("radius")
        expanded = sp.expand(self.state._radical(value, key))
        return sp.factor_terms(expanded.xreplace({key: sp.sqrt(self.state.radius2)}))

    def is_null(self):
        """Test the Euler operator on every acceleration, without using the ODE."""
        return all(self.state.zero(e) for e in (*self.hessian, *self.force))

    def bracket(self, f, g):
        """Canonical Poisson bracket pulled back by the local Legendre map."""
        if self.state.zero(self.determinant):
            raise ValueError("Скобка требует невырожденной матрицы скоростей")
        A = self.momentum.jacobian(self.q)
        inv = self.hessian.inv(method="DM").T

        def partials(e):
            dp = inv * sp.Matrix([sp.diff(e, u) for u in self.v])
            dq = sp.Matrix([sp.diff(e, x) for x in self.q]) - A.T * dp
            return dq, dp

        fq, fp = partials(f)
        gq, gp = partials(g)
        return self.state.reduce(fq.dot(gp) - fp.dot(gq))


@dataclass(frozen=True)
class Recovery:
    size: int
    null: tuple
    representatives: tuple
    weights: tuple
    selected: Action | None

    @property
    def status(self):
        if not self.representatives:
            return "ONLY_NULL" if self.null else "EMPTY"
        return "REGULAR" if self.selected else "SINGULAR_ONLY"


def _regular_member(state, representatives):
    """Find a regular member without assuming any particular kinetic metric."""
    if not representatives:
        return (), None
    size = len(representatives)
    actions = [Action(state, e) for e in representatives]

    def attempt(weights):
        candidate = Action(state, _linear(weights, representatives))
        if state.zero(candidate.determinant):
            return None
        # Fix only the scale of the reported representative, after the search.
        scale = next(
            (s for s in candidate.hessian.diagonal() if s.is_Rational and s != 0), sp.S.One
        )
        return tuple(w / scale for w in weights), Action(
            state, sp.factor_terms(candidate.lagrangian / scale)
        )

    # Prefer a diagonal kinetic term when the basis already contains one.
    diagonal = tuple(sp.Integer(bool(a.hessian.is_diagonal())) for a in actions)
    for weights in (diagonal, (sp.S.One,) * size):
        found = attempt(weights)
        if found:
            return found
    # The symbolic determinant decides the whole span, even when every
    # displayed basis vector is singular. Degree in each weight is at most n.
    cs = _unknowns(actions)
    W = sum((c * a.hessian for c, a in zip(cs, actions)), sp.zeros(len(actions[0].q)))
    determinant = W.det(method="domain-ge")
    if state.zero(determinant):
        return (), None
    values = []
    for c in cs:
        for value in range(W.rows + 1):
            test = determinant.xreplace({c: sp.Integer(value)})
            if not state.zero(test):
                determinant = test
                values.append(sp.Integer(value))
                break
    result = attempt(tuple(values))
    if not result:
        raise ArithmeticError("Не удалось специализировать определитель")
    return result


def recover(flow, degree, extra=()):
    q, v = _split(flow.state)
    if any(not flow.state.zero(rate - u) for rate, u in zip(flow.rates, v)):
        raise ValueError(
            "В начале состояния ожидаются координаты с производными, равными скоростям"
        )
    basis = monomials(flow.state.variables, degree, extra)
    if not basis:
        raise ValueError("Нужен непустой вариационный базис")
    if extra:
        _independent(flow.state, basis)
    cs = _unknowns(basis)
    template = Action(flow.state, _linear(cs, basis))
    # Two kernels. On the supplied flow a null term is invisible as well,
    # so quotient it out using the full off-shell Euler operator.
    M, _ = flow.state.matrix(template.residual(flow.rates[len(q) :]), cs, radial_first=True)
    W, _ = flow.state.matrix(template.hessian, cs, radial_first=True)
    on_shell = tuple(primitive_kernel(M))
    off_shell = tuple(primitive_kernel(M.col_join(W)))
    null = tuple(_linear(w, basis) for w in off_shell)
    if any(not Action(flow.state, e).is_null() for e in null):
        raise ArithmeticError("Ненулевое вариационное выражение попало в ядро")
    image = W * sp.Matrix(len(cs), len(on_shell), lambda i, j: on_shell[j][i])
    pivots = image.to_DM().rref()[1]
    reps = tuple(_linear(on_shell[j], basis) for j in pivots)
    if len(reps) + len(null) != len(on_shell):
        raise ArithmeticError("Несовместимые размерности вариационных пространств")
    weights, candidate = _regular_member(flow.state, reps)
    if candidate and any(
        not flow.state.zero(x - y) for x, y in zip(candidate.flow.rates, flow.rates)
    ):
        raise ArithmeticError("Восстановленный лагранжиан меняет динамику")
    return Recovery(len(basis), null, reps, weights, candidate)


@dataclass(frozen=True)
class Symmetry:
    field: tuple
    boundary: sp.Expr
    charge: sp.Expr


def noether(action, point_degree=1, boundary_degree=2, boundaries=()):
    """Find time-independent point transformations up to a total derivative."""
    q, v = action.q, action.v
    generators = monomials(q, point_degree, constant=True)
    potentials = monomials(q, boundary_degree, boundaries)
    if any(e.has(*v) for e in boundaries):
        raise ValueError("Граничная функция должна зависеть только от координат и параметров")
    if boundaries:
        _independent(action.state, potentials)
    count = len(q) * len(generators) + len(potentials)
    if count > 1000:
        raise Unresolved("Слишком большой базис точечных симметрий")
    cs = _unknowns(range(count))
    d = len(generators)
    xi = tuple(_linear(cs[i * d : (i + 1) * d], generators) for i in range(len(q)))
    F = _linear(cs[len(q) * d :], potentials)
    total = lambda e: _linear(v, (sp.diff(e, x) for x in q))
    variation = (
        _linear(xi, action.gradient) + _linear(tuple(map(total, xi)), action.momentum) - total(F)
    )
    M, _ = action.state.matrix([variation], cs, radial_first=True)
    result = []
    for row in primitive_kernel(M):
        values = dict(zip(cs, row))
        field = tuple(e.xreplace(values) for e in xi)
        boundary = F.xreplace(values)
        if not action.state.zero(variation.xreplace(values)):
            raise ArithmeticError("Нарушено условие симметрии действия")
        charge = action.state.reduce(_linear(field, action.momentum) - boundary)
        if not action.state.zero(action.flow.derivative(charge)):
            raise ArithmeticError("Заряд Нётер не сохраняется")
        result.append(Symmetry(field, boundary, charge))
    return tuple(result)


def relations(action, symmetries):
    """Fit affine structure coefficients and cross-check by prolonged transformations."""
    charges = tuple(s.charge for s in symmetries)
    terms = (*charges, sp.S.One)
    cs = _unknowns(terms)
    target = _linear(cs, terms)
    for i, j in combinations(range(len(charges)), 2):
        value = action.bracket(charges[i], charges[j])
        field = symmetries[j].field
        lifted = field + tuple(action.flow.derivative(e) for e in field)
        check = Flow(action.state, lifted).derivative(charges[i])
        if not action.state.zero(value - check):
            raise ArithmeticError("Скобка не согласуется с преобразованием Нётер")
        solution = fit(action.state, [target - value], cs)
        if solution.status == "UNIQUE_GENERIC":
            yield i, j, value, tuple(solution.substitutions[c] for c in cs)
        else:
            yield i, j, value, None


def _center(action, symmetries, table):
    """Try constant shifts that remove the central terms simultaneously."""
    if any(w is None for _, _, _, w in table):
        return "UNRESOLVED", ()
    if not any(w[-1] for _, _, _, w in table):
        return "LINEAR", (sp.S.Zero,) * len(symmetries)
    cs = _unknowns(symmetries)
    equations = [_linear(cs, w[:-1]) - w[-1] for _, _, _, w in table]
    result = fit(action.state, equations, cs)
    if result.status == "INCONSISTENT_GENERIC":
        return "ESSENTIAL_CONSTANTS", (sp.S.Zero,) * len(cs)
    choices = dict.fromkeys(result.free, sp.S.Zero)
    shifts = tuple(result.substitutions.get(c, c).xreplace(choices) for c in cs)
    if any(not action.state.zero(e.xreplace(dict(zip(cs, shifts)))) for e in equations):
        raise ArithmeticError("Некорректный сдвиг зарядов")
    return "SHIFTED_LINEAR", shifts


def analyze(flow, options, env, substitutions, direct=None):
    """Return an audit trail and the actual expressions for Lean generation."""
    if not isinstance(options, dict):
        raise TypeError("action должна быть таблицей")
    fields = {"point_degree", "boundary_degree", "boundaries"}
    if direct is None:
        fields.update(("degree", "extra"))
    if set(options) - fields:
        raise ValueError("Неизвестные поля action: " + ", ".join(sorted(set(options) - fields)))

    def read(key):
        return tuple(e.xreplace(substitutions) for e in env.vector(options.get(key, [])))

    def display(expr):
        value = sp.factor_terms(expr)
        if flow.state.radius2 is not None:
            value = flow.state._radical(value, sp.Symbol("r"))
        return str(value)

    def values(items):
        return [display(e) for e in items]

    report = {}
    boundaries = read("boundaries")
    action = direct
    if action is None:
        result = recover(flow, options.get("degree", 2), read("extra"))
        report.update(
            status=result.status,
            mode="INVERSE",
            basis_size=result.size,
            null=values(result.null),
            representatives=values(result.representatives),
            weights=values(result.weights),
        )
        if result.selected is None:
            return report, None, (), ()
        action = result.selected
    else:
        report.update(status="REGULAR", mode="DIRECT")
    if not flow.state.zero(flow.derivative(action.energy)):
        raise ArithmeticError("Энергия не сохраняется")
    generators = noether(
        action, options.get("point_degree", 1), options.get("boundary_degree", 2), boundaries
    )
    table = list(relations(action, generators))
    closure, shifts = _center(action, generators, table)
    if not shifts:
        shifts = (sp.S.Zero,) * len(generators)
    charges = [flow.state.reduce(s.charge + d) for s, d in zip(generators, shifts)]
    report.update(
        lagrangian=display(action.lagrangian),
        momentum=values(action.momentum),
        gradient=values(action.gradient),
        energy=display(action.energy),
        velocity_hessian=[values(row) for row in action.hessian.tolist()],
        determinant=display(action.determinant),
        symmetries=[
            {
                "field": values(s.field),
                "boundary": display(s.boundary),
                "raw_charge": display(s.charge),
                "shift": display(shift),
                "charge": display(J),
            }
            for s, shift, J in zip(generators, shifts, charges)
        ],
        closure=closure,
        brackets=[],
    )
    for i, j, value, w in table:
        entry = {"pair": [i + 1, j + 1], "expression": display(value)}
        if w is not None:
            constant = w[-1] - _linear(shifts, w[:-1])
            if not flow.state.zero(value - _linear(charges, w[:-1]) - constant):
                raise ArithmeticError("Ошибка в скобке зарядов после сдвига")
            entry.update(coefficients=values(w[:-1]), constant=display(constant))
        report["brackets"].append(entry)
    extra_guards = [action.determinant]
    extra_guards.extend(e.as_numer_denom()[1] for e in shifts)
    return report, action, (action.energy, *charges), tuple(extra_guards)
