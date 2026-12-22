"""Exact initial value propagators and coupled observation channels."""

from dataclasses import dataclass
from fractions import Fraction as Q

import sympy as sp

from .bridge_models import num
from .expressions import Expressions, symbols
from .repair_models import Band
from .resolve_models import affine

TIME = sp.Symbol("t")


def check(ok, message="Проверьте входные данные или сертификаты transport"):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Column:
    name: str

    def show(self, names):
        return self.name


@dataclass(frozen=True)
class Flow:
    names: tuple
    origin: Q
    states: dict
    rates: dict
    channels: dict
    terms: tuple
    train: tuple
    test: tuple
    budget: int


def polynomial(source, params, states, *, initial=False):
    scope = tuple(params) if initial else (*params, *states, TIME)
    env = Expressions(scope)
    raw = env.parse(source)
    check(not env.nonzero, "Правая часть должна быть полиномом без полюсов")
    # Extract coefficients before substitution, so products of unknown
    # parameters or fields cannot disappear on a special trajectory.
    unknowns = params if initial else (*params, *states)
    poly = sp.Poly(raw, TIME, *unknowns)
    check(
        poly.degree(TIME) <= 16 and all(sum(term[1:]) <= 1 for term in poly.monoms()),
        "Нужна аффинная правая часть с полиномиальными коэффициентами",
    )
    return raw


def read(spec):
    required = {"parameters", "flow", "channels", "data"}
    check(
        isinstance(spec, dict)
        and required <= set(spec) <= required | {"origin", "tests", "budget", "moments"}
    )
    params = symbols(spec["parameters"])
    check(1 <= len(params) <= 24 and TIME not in params)
    origin = num(spec.get("origin", "0"))
    states = {}
    rates = {}
    rows = spec["flow"]
    check(isinstance(rows, list) and 1 <= len(rows) <= 12)
    for row in rows:
        check(isinstance(row, list) and len(row) == 3)
        label, initial, rhs = row
        (name,) = symbols([label])
        check(name not in (*params, *states, TIME))
        base = polynomial(initial, params, states, initial=True)
        rate = polynomial(rhs, params, states)
        integrated = sp.Poly(rate.xreplace(states), TIME).integrate()
        check(integrated.degree() <= 24, "Степень траектории выше 24")
        curve = sp.expand(base + integrated.as_expr() - integrated.eval(origin))
        check(sp.expand(curve.diff(TIME) - rate.xreplace(states)) == 0)
        check(sp.expand(curve.subs(TIME, origin) - base) == 0)
        states[name] = curve
        rates[name] = rate
    raw = spec["channels"]
    check(isinstance(raw, dict) and 1 <= len(raw) <= 48)
    symbols(list(raw))
    channels = {}
    for key, source in raw.items():
        env = Expressions((*params, *states, TIME))
        formula = env.parse(source)
        check(all(g.free_symbols <= {TIME} for g in env.nonzero), "Полюс с неизвестным параметром")
        channels[key] = (formula, tuple(env.nonzero))
    train, test = [], []
    for key, dest in (("data", train), ("tests", test)):
        block = spec.get(key, [])
        check(isinstance(block, list) and len(block) <= 128)
        for r in block:
            check(isinstance(r, list) and len(r) == 5)
            label, which, t, value, width = r
            check(which in channels)
            x = num(t)
            expr, guards = channels[which]
            check(
                all(g.subs(TIME, x) != 0 and g.subs(TIME, x).is_finite for g in guards),
                "Полюс измерительного канала",
            )
            observed = expr.subs(TIME, x)
            # Validate the observation as a linear readout of the local state.
            affine(observed, (*params, *states))
            f = affine(observed.xreplace({k: v.subs(TIME, x) for k, v in states.items()}), params)
            y = None if key == "tests" and value == "?" else num(value)
            w = num(width)
            check(w >= 0)
            dest.append(Band(label, f.row, f.offset, y, w))
    check(train)
    symbols([b.name for b in train + test])
    terms = tuple(Column(str(p)) for p in params)
    budget = spec.get("budget", len(terms))
    check(type(budget) is int and 0 <= budget <= len(terms))
    return Flow(params, origin, states, rates, channels, terms, tuple(train), tuple(test), budget)
