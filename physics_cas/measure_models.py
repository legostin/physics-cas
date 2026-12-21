"""Translate radial actions, differential profiles and lab models to regular rational ODEs."""

from dataclasses import dataclass

import sympy as sp

from . import frames, lab
from .curvature import phi
from .expressions import Expressions, symbols
from .profiles import parse_flow
from .validated import Interval, System

s = sp.Symbol("s")


def number(value):
    return Expressions(()).parse(value)


def interval(value):
    if isinstance(value, list):
        if len(value) != 2:
            raise ValueError("Для интервала нужны две границы")
        a, b = map(number, value)
        if a > b:
            raise ValueError("Перепутаны границы интервала")
        return Interval.point(a).hull(Interval.point(b))
    return Interval.point(number(value))


@dataclass(frozen=True)
class Couplings:
    variables: tuple
    initial: tuple
    rates: tuple
    gauge: object
    energy: object
    positive: tuple
    guards: tuple

    def derivative(self, f):
        return f.diff(s) + sum(
            f.diff(v) * rate for v, rate in zip(self.variables, self.rates, strict=True)
        )


def canonical(d, spec):
    """Lift the inverse scalar distance and conformal factor into the state."""
    theory, guards = frames.action_domain(d, spec)
    x = theory.variable
    n = d - 2
    B, J = theory.B, theory.metric
    if B == 1 and J == 1:
        return Couplings(
            (),
            (),
            (),
            theory.Z.subs(x, s),
            theory.V.subs(x, s),
            (),
            tuple(g.subs(phi, s + theory.anchor) for g in guards),
        )
    speed, b = sp.symbols("_speed _b")
    # dx/ds = 1/sqrt(J), b = B^(-1/n). These initial values may be irrational.
    rates = (speed, sp.factor(-J.diff(x) / (2 * J**2)), -b * speed * B.diff(x) / (n * B))
    start = (
        Interval.point(0),
        Interval.root(1 / J.subs(x, 0), 2),
        Interval.root(1 / B.subs(x, 0), n),
    )
    return Couplings(
        (x, speed, b),
        start,
        rates,
        theory.Z * b ** (n - 2),
        theory.V * b ** (n + 2),
        (B, J, speed, b),
        tuple(g.subs(phi, x + theory.anchor) for g in guards),
    )


def couplings(d, model, parameters):
    if not isinstance(model, dict):
        raise TypeError("Проверьте модель")
    if set(model) == {"action"} and not parameters:
        return canonical(d, model["action"])
    if set(model) == {"flow"}:
        axes, start, rates, outputs, guards = parse_flow(model["flow"], parameters)
        return Couplings(axes[1:], tuple(map(Interval.point, start)), rates, *outputs, (), guards)
    raise ValueError("Нужны коэффициенты действия или дифференциальные связи")


def radial(d, model, scene, parameter=None):
    if type(d) is not int or not 4 <= d <= 64:
        raise ValueError("Поддержаны размерности от 4 до 64")
    if (
        not isinstance(scene, dict)
        or set(scene) - {"radius", "norm", "slope", "electric", "magnetic"}
        or not {"radius", "norm", "slope"} <= set(scene)
    ):
        raise ValueError("Нужны radius, norm и slope")
    radius = number(scene["radius"])
    initial = tuple(interval(scene.get(k, "0")) for k in ("norm", "slope", "electric", "magnetic"))
    if radius <= 0 or initial[0].lo <= 0:
        raise ValueError("Нужны положительные радиус и норма")
    if d != 4 and initial[-1] != Interval.point(0):
        raise ValueError("Магнитный заряд поддержан только при D=4")
    params = (
        parameter if isinstance(parameter, tuple) else (() if parameter is None else (parameter,))
    )
    law = couplings(d, model, params)
    r, N, u, Q, P, h, Y = sp.symbols("_r _N _u _Q _P _h _Y")
    n = d - 2
    G, U = law.gauge, law.energy
    E = Q / (r**n * G)
    F2 = 2 * (P**2 / r ** (2 * n) - E**2)
    dh = r * u**2 / n
    rho = N * u**2 / 2 + U + (Q**2 / G + P**2 * G) / (2 * r ** (2 * n))
    dN = (n - 1) * (1 - N) / r - 2 * r * rho / n
    force = law.derivative(U) + law.derivative(G) * F2 / 4
    du = (force - (dN + N * (dh + n / r)) * u) / N
    states = (N, u, Q, P, h, Y, s, *law.variables, *params)
    rates = (
        dN,
        du,
        0,
        0,
        dh,
        Y * (dN / N + 2 * dh),
        u,
        *(f * u for f in law.rates),
        *(0 for _ in params),
    )
    outputs = {"norm": N, "scalar": s, "lapse": h, "clock": Y, "electric": E, "field2": F2}
    system = System(r, states, rates, outputs, (r, N, G, Y, *law.positive), law.guards)
    return (
        system,
        radius,
        (*initial, Interval.point(0), Interval.point(1), Interval.point(0), *law.initial),
    )


def laboratory(model, scene, outputs, parameter=None):
    if (
        not isinstance(model, dict)
        or set(model) - {"lab", "parameters"}
        or not isinstance(model.get("lab"), dict)
    ):
        raise ValueError("Укажите модель lab")
    if not isinstance(scene, dict) or set(scene) != {"at", "initial"}:
        raise ValueError("Укажите at и initial")
    spec = model["lab"]
    params = symbols(spec.get("parameters", []))
    free = (
        parameter if isinstance(parameter, tuple) else (() if parameter is None else (parameter,))
    )
    if not set(free) <= set(params):
        raise ValueError("Параметр не задан в модели lab")
    params = tuple(p for p in params if p not in free)
    values = model.get("parameters", {})
    if not isinstance(values, dict) or set(values) != set(map(str, params)):
        raise ValueError("Задайте значения всех параметров lab")
    # Parameters with interval uncertainty are constant states, with zero velocity.
    program, _, _, _, _, guards = lab.model(spec, {})
    variables = program.state.variables
    initial = scene["initial"]
    if not isinstance(initial, dict) or set(initial) != set(map(str, variables)):
        raise ValueError("Нужны начальные данные для всех переменных lab")
    states = variables + params
    state = tuple(interval((initial | values)[str(k)]) for k in states)
    states = (*states, *free)
    rates = program.rates + (0,) * (len(states) - len(variables))
    if not isinstance(outputs, dict) or not outputs:
        raise ValueError("Нужна таблица каналов outputs")
    env = Expressions(states)
    signals = {name: env.parse(outputs[name]) for name in sorted(outputs)}
    guards = (*guards, *sorted(env.nonzero, key=str))
    return (
        System(sp.Symbol("_t"), states, rates, signals, nonzero=guards),
        number(scene["at"]),
        state,
    )
