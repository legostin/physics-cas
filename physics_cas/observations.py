"""Local scalar diagnostics of on-shell models, on a specified coordinate slice."""

from dataclasses import dataclass

import sympy as sp

from . import curved
from .curvature import phi

PROBES = {"ricci", "ricci2", "field2", "electric2", "scalar", "gradient2", "mass2"}
POSITIVE = {"curvature", "kinetic", "gauge"}


def linear_mass(system):
    """Coefficient in (box - m²)δφ = 0, for a decoupled constant background."""
    if system.scalar.has(*system.axes):
        raise ValueError("Для mass2 нужен постоянный фон скалярного поля")
    for term in (system.curvature, system.gauge, system.energy):
        if system.evaluate(term.diff(phi)) != 0:
            raise ValueError("Для mass2 требуется B′ = Z′ = V′ = 0 на фоне")
    kinetic = system.evaluate(system.kinetic)
    if kinetic == 0:
        raise ValueError("Нулевой кинетический коэффициент")
    source = (
        system.curvature.diff(phi) * system.ricci_scalar / 2
        - system.energy.diff(phi)
        - system.gauge.diff(phi) * system.F2 / 4
    )
    return sp.cancel(-system.evaluate(source.diff(phi)) / kinetic)


def observable(system, observer, name):
    i = system.axes.index(observer)
    if name == "ricci":
        return system.ricci_scalar
    if name == "ricci2":
        mixed = system.metric.inverse * system.metric.ricci
        return sp.cancel(sp.trace(mixed * mixed))
    if name == "field2":
        return system.F2
    if name == "electric2":
        e = system.strength[:, i]
        return sp.cancel(-e.dot(system.metric.inverse * e) / system.metric.matrix[i, i])
    if name == "scalar":
        return system.scalar
    if name == "gradient2":
        return system.scalar_kinetic
    if name == "mass2":
        return linear_mass(system)
    raise ValueError("Неизвестный канал " + name)


@dataclass(frozen=True)
class Template:
    system: object
    variables: tuple
    relations: tuple
    guards: tuple
    background: dict


def compile_model(data):
    # A comparison supplies its own slice. The template's slice examples are
    # deliberately not imposed as conditions on new candidates.
    spec = {k: v for k, v in data.items() if k != "slice"}
    run = curved.experiment(spec)
    if run.report["status"] not in ("SYMBOLIC", "CONDITIONAL"):
        raise ValueError("Нет проверенного фонового решения: " + run.report["status"])
    solution = run.solution
    guards = [g.xreplace(solution.substitutions) for g in curved.model(spec).guards]
    return Template(
        run.system,
        solution.variables,
        solution.relations,
        tuple(guards),
        {
            k: run.report[k]
            for k in (
                "status",
                "fit",
                "checked_components",
                "differential_identities",
                "nonzero",
                "ricci_scalar",
                "maxwell_square",
            )
            if k in run.report
        },
    )


@dataclass(frozen=True)
class Profile:
    system: object
    positive: dict
    nonzero: dict
    signals: dict


def profile(template, parameters, observer, at, probes, positive):
    if set(parameters) != set(template.variables):
        raise ValueError("Задайте все свободные параметры модели " + str(template.variables))
    if any(v.xreplace(parameters) != 0 for v in template.relations):
        raise ValueError("Значения нарушают алгебраические условия решения")
    nonzero = {}
    for g in template.guards:
        value = sp.cancel(g.xreplace(parameters).xreplace(at))
        if value == 0:
            raise ValueError("Сечение целиком вне карты")
        nonzero[str(g)] = value

    system = curved.specialize(template.system, parameters)
    # With the observer first, negative leading determinants are equivalent
    # to a timelike observer and a positive-definite spatial Schur complement.
    i = system.axes.index(observer)
    order = [i] + [j for j in system.slots if j != i]
    matrix = system.metric.matrix.extract(order, order).xreplace(at)
    conditions = {
        f"minor{j}": -sp.cancel(matrix[:j, :j].det(method="domain-ge"))
        for j in range(1, len(order) + 1)
    }
    for key in sorted(positive | ({"kinetic"} if "mass2" in probes else set())):
        conditions[key] = system.evaluate(getattr(system, key)).xreplace(at)

    # A null observer on the entire slice excludes this setting. Its electric
    # field has no normalized value, even when F also vanishes there.
    signals = {
        name: sp.cancel(observable(system, observer, name).xreplace(at))
        for name in probes
        if name != "electric2" or conditions["minor1"] != 0
    }
    return Profile(system, conditions, nonzero, signals)


def equalities(profiles):
    """Equality in the full common chart before restricting to the slice."""
    groups = {}
    for name, items in (
        ("metric", lambda s: tuple(s.metric.matrix)),
        ("strength", lambda s: tuple(s.strength)),
        ("scalar", lambda s: (s.scalar,)),
        ("action", lambda s: (s.curvature, s.kinetic, s.gauge, s.energy)),
    ):
        classes = {}
        for label, p in profiles.items():
            key = tuple(sp.cancel(item) for item in items(p.system))
            classes.setdefault(key, []).append(label)
        groups[name] = list(classes.values())
    return groups


def directions(profiles, unknowns, axis):
    """Exact kernel of affine *functions* on open intervals, not a point Jacobian."""
    rows = []
    summary = {}
    for label, profile in profiles.items():
        for g in [*profile.positive.values(), *profile.nonzero.values()]:
            if g.has(*unknowns):
                raise ValueError("Для infer область наблюдений должна быть общей")
        scene_rows = []
        for signal in profile.signals.values():
            linear = [sp.cancel(signal.diff(u)) for u in unknowns]
            if any(v.has(*unknowns) for v in linear):
                raise ValueError("Для infer нужны аффинные зависимости")
            denom = sp.lcm([v.as_numer_denom()[1] for v in linear])
            polys = [sp.Poly(sp.cancel(v * denom), axis, domain=sp.QQ) for v in linear]
            degree = max(0, *(p.degree() for p in polys))
            scene_rows.extend([[p.nth(i) for p in polys] for i in range(degree + 1)])
        rows.extend(scene_rows)
        summary[label] = {
            "signals": {k: str(sp.factor(v)) for k, v in profile.signals.items()},
            "rank": sp.Matrix(scene_rows).rank(),
        }
    matrix = sp.Matrix(rows) if rows else sp.zeros(0, len(unknowns))
    rank = matrix.rank()
    kernel = matrix.nullspace()
    if rank + len(kernel) != len(unknowns) or any(any(matrix * u) for u in kernel):
        raise ArithmeticError("Неверное ядро оператора наблюдений")
    return {
        "parameters": list(map(str, unknowns)),
        "accessible": summary,
        "rank": rank,
        "nullspace": [list(map(str, v)) for v in kernel],
        "independent_rows": [list(map(str, rows[i])) for i in matrix.T.rref()[1]],
    }


def first_difference(a, b, at):
    """Lowest powers in the difference of equation residuals for φ = φ₀ + εψ.

    ψ, its gradient and its symmetric covariant Hessian are independent jets.
    The metric and Maxwell field are held fixed. Orders are generic on the slice.
    """
    if (
        a.scalar.has(*a.axes)
        or sp.cancel(a.scalar - b.scalar) != 0
        or any(sp.cancel(v) for v in a.metric.matrix - b.metric.matrix)
        or any(sp.cancel(v) for v in a.strength - b.strength)
    ):
        return None
    terms = ("curvature", "kinetic", "gauge", "energy")
    B, K, Z, V = diffs = [getattr(a, k) - getattr(b, k) for k in terms]
    if any(a.evaluate(t) != 0 for t in diffs) or not a.evaluate(a.gauge):
        return None
    t = sp.Dummy("displacement")

    def order(value):
        expr = sp.cancel(value.xreplace(at).xreplace({phi: a.scalar + t}))
        if expr == 0:
            return sp.oo
        num, den = expr.as_numer_denom()
        if den.subs(t, 0) == 0:
            raise ArithmeticError("Неаналитическая связь в точке разложения")
        return min(power[0] for power in sp.Poly(num, t).monoms())

    def finite(n):
        return int(n) if n != sp.oo else None

    # For D >= 2 the Hessian part of (I box - Hess)B detects any nonconstant
    # B difference. It cannot be canceled by a gradient-only or algebraic term.
    # If B agrees to this order, the kinetic tensor is an independent jet.
    identity = sp.eye(len(a.axes))
    stress = a.raised * a.strength.T - identity * a.F2 / 4
    algebraic = min(order(v) for v in V * identity - Z * stress)
    curvature, kinetic = order(B), order(K)
    # Constant nonzero Z at the background implies div F = 0. The remaining
    # Maxwell term is Z'(φ) F^{ij} ∂_i φ. A derivative lowers the power by one.
    field = any(sp.cancel(v.xreplace(at)) for v in a.strength)
    source = (B * a.ricci_scalar / 2 - V - Z * a.F2 / 4).diff(phi)
    return {
        "metric": finite(min(curvature, kinetic + 2, algebraic)),
        "maxwell": finite(order(Z)) if field else None,
        "scalar": finite(min(kinetic + 1, order(source))),
    }
