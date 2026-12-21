"""Canonical scalar couplings given by a rational action or a differential system."""

from dataclasses import dataclass

import sympy as sp

from .expressions import Expressions, symbols
from .frame_series import canonical
from .frames import read_theory
from .taylor import Jet, evaluate, solve


@dataclass(frozen=True)
class Profiles:
    gauge: Jet
    energy: Jet

    def __post_init__(self):
        if self.gauge.c[0] <= 0:
            raise ValueError("Требуется положительный коэффициент Максвелла")

    def describe(self):
        return {"gauge": self.gauge.strings(), "energy": self.energy.strings()}


def from_theory(theory, order):
    coeffs, _ = canonical(theory, order)
    return Profiles(*(Jet(coeffs[k]) for k in ("gauge", "energy")))


def parse_flow(spec, parameters=()):
    """Auxiliary fields are functions of canonical distance s, not spacetime coordinates."""
    if not isinstance(spec, dict) or set(spec) != {"initial", "derivative", "gauge", "energy"}:
        raise ValueError("Нужны initial, derivative, gauge, energy")
    initial, rates = spec["initial"], spec["derivative"]
    if (
        not isinstance(initial, dict)
        or not isinstance(rates, dict)
        or set(initial) != set(rates)
        or "s" in initial
        or len(initial) > 16
    ):
        raise ValueError("Проверьте переменные и производные, имя s зарезервировано")
    names = sorted(initial)
    axes = symbols(["s", *names])
    start = Expressions(()).vector([initial[k] for k in names])
    env = Expressions(axes + parameters)
    derivatives = env.vector([rates[k] for k in names])
    outputs = env.vector([spec["gauge"], spec["energy"]])
    anchor = dict(zip(axes, (sp.S.Zero, *start), strict=True))
    for guard in env.nonzero:
        v = guard.xreplace(anchor)
        if v == 0 or (not v.free_symbols and not v.is_finite):
            raise ValueError("Знаменатель обращается в ноль в начальной точке")

    return axes, start, derivatives, outputs, tuple(sorted(env.nonzero, key=str))


def flow(spec, order):
    axes, start, derivatives, outputs, _ = parse_flow(spec)

    def rhs(*args):
        return evaluate(derivatives, dict(zip(axes, args, strict=True)))

    values = (Jet.coordinate(0, order), *solve(rhs, start, order))
    return Profiles(*evaluate(outputs, dict(zip(axes, values, strict=True))))


def read_profiles(dimension, model, order):
    if not isinstance(model, dict):
        raise TypeError("Ожидалось описание модели")
    if set(model) == {"action"}:
        return from_theory(read_theory(dimension, model["action"]), order)
    if set(model) == {"flow"}:
        return flow(model["flow"], order)
    raise ValueError("Задайте одно из полей action, flow")


def normalize(vector):
    scale = sp.ilcm(*(int(u.q) for u in vector)) * sp.sign(next(v for v in vector if v))
    return tuple(v * scale for v in vector)


def infer_rate(gauge, max_power=6):
    """Fit (G'/G)^2 = (a+b G^k)/(c+d G^k), reserving the last two equations.

    A first-order squared-velocity equation also admits spuriously constant solutions
    at a turning point. Differentiate its nonconstant branch and test its actual IVP.
    """
    g = gauge
    if g.order < 7 or not any(g.c[1:]):
        return []
    rate = (g.derivative() / g) ** 2
    unit = Jet.constant(1, rate.order)
    candidates = []
    for k in range(1, max_power + 1):
        u = (g**k).cut(rate.order)
        columns = (unit, u, -rate, -rate * u)
        rows = sp.Matrix([v.c for v in columns]).T
        basis = rows[:-2, :].nullspace()
        if len(basis) != 1:
            continue
        v = basis[0]
        a, b, c, d = normalize(v)
        if not c + d * g.c[0] ** k or any(rows[-2:, :] * v):
            continue
        # For a constant rate, this four-column library has more than one null vector.
        num = f"({a}+({b})*g^{k})"
        den = f"({c}+({d})*g^{k})"
        rhs = f"g*{num}/{den}+({k * (b * c - a * d) / 2})*g^{k + 1}/{den}^2"
        spec = {
            "initial": {"g": str(g.c[0]), "v": str(g.c[1])},
            "derivative": {"g": "v", "v": rhs},
            "gauge": "g",
            "energy": "0",
        }
        try:
            trial = flow(spec, g.order)
        except ValueError:
            # Do not export equations outside the public expression language.
            continue
        if trial.gauge == g:
            candidates.append(
                {
                    "power": k,
                    "coefficients": list(map(str, (a, b, c, d))),
                    "fit_through": rate.order - 2,
                    "checked_through": rate.order,
                    "gauge_flow": spec,
                }
            )
    return candidates


def infer_rational(series, variable, max_degree=8):
    """Minimal total degree Padé fit. Require a unique denominator and two unused rows."""
    n = series.order - 2
    if n < 2:
        return None
    values = series.c
    for size in range(min(n, max_degree) + 1):
        for den in range(size + 1):
            num = size - den
            # Rows of Q(s) H(s) above degree num. Include q0 in the homogeneous system.
            matrix = sp.Matrix(
                [
                    [values[i - j] if j <= i else 0 for j in range(den + 1)]
                    for i in range(num + 1, series.order + 1)
                ]
            )
            basis = matrix[:-2, :].nullspace()
            if len(basis) != 1 or not basis[0][0] or any(matrix[-2:, :] * basis[0]):
                continue
            q = basis[0] / basis[0][0]
            p = [sum(q[j] * values[i - j] for j in range(min(i, den) + 1)) for i in range(num + 1)]
            numerator = sum(c * variable**i for i, c in enumerate(p))
            denominator = sum(c * variable**i for i, c in enumerate(q))
            return sp.factor(numerator / denominator)
    return None
