"""Compile shared affine measurement channels and fractional contrasts."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import comb

import sympy as sp

from .bridge_models import num
from .contrast import dot
from .expressions import Expressions, symbols
from .repair_models import Band
from .scaling_laws import integer


def check(ok, message="Проверьте входные данные или сертификат resolve"):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Form:
    row: tuple
    offset: Q

    def at(self, x):
        return self.offset + dot(self.row, x)

    def pad(self):
        return Form(self.row + (Q(0),) * len(self.row), self.offset)


@dataclass(frozen=True)
class Effect:
    top: Form
    bottom: Form

    def at(self, x):
        d = self.bottom.at(x)
        check(d > 0, "Знаменатель должен быть положителен")
        return self.top.at(x) / d

    def pad(self):
        return Effect(self.top.pad(), self.bottom.pad())


@dataclass(frozen=True)
class Probe:
    name: str
    form: Form
    width: Q
    cost: int


@dataclass(frozen=True)
class Problem:
    names: tuple
    data: tuple
    probes: tuple
    effects: dict
    budget: int
    anchors: tuple
    nuisance: tuple
    joint: tuple


def affine(expr, params):
    zeros = dict.fromkeys(params, 0)
    a = expr.subs(zeros)
    c = tuple(expr.diff(p).subs(zeros) for p in params)
    check(
        all(x.is_Rational for x in (a, *c)) and sp.expand(expr - a - dot(params, c)) == 0,
        "Канал должен быть аффинным по неизвестным параметрам",
    )
    return Form(tuple(map(Q, c)), Q(a))


def read(spec):
    if isinstance(spec, dict) and "shell" in spec:
        from .resolve_shell import expand

        spec = expand(spec)
    keys = {"parameters", "channels", "data", "effects"}
    check(
        isinstance(spec, dict)
        and keys
        <= set(spec)
        <= keys | {"variables", "probes", "budget", "anchors", "nuisance", "joint"}
    )
    params = symbols(spec["parameters"])
    axes = symbols(spec.get("variables", []))
    check(1 <= len(params) <= 12 and len(axes) <= 8 and not set(axes) & set(params))
    raw = spec["channels"]
    check(isinstance(raw, dict) and 1 <= len(raw) <= 48)
    symbols(list(raw))
    channels = {}
    for name, source in raw.items():
        env = Expressions(params + axes)
        expr = env.parse(source)
        check(
            all(not guard.free_symbols.intersection(params) for guard in env.nonzero),
            "Деление на неизвестную величину в канале",
        )
        channels[name] = (expr, env.nonzero)

    def form(name, xs):
        check(name in channels and isinstance(xs, list) and len(xs) == len(axes))
        subs = dict(zip(axes, map(num, xs), strict=True))
        expr, guards = channels[name]
        check(all(g.subs(subs) != 0 and g.subs(subs).is_finite for g in guards), "Полюс в канале")
        return affine(expr.subs(subs), params)

    data, probes = [], []
    for key, items, limit in (("data", data, 48), ("probes", probes, 20)):
        values = spec.get(key, [])
        check(isinstance(values, list) and len(values) <= limit)
        for row in values:
            check(isinstance(row, list) and len(row) == 5)
            label, name, xs, y, w = row
            f = form(name, xs)
            if key == "data":
                items.append(Band(label, f.row, f.offset, num(y), num(w)))
            else:
                check(type(w) is int and 1 <= w <= 1000, "Стоимость пробы от 1 до 1000")
                items.append(Probe(label, f, num(y), w))
            check(items[-1].width >= 0, "Полуширина не может быть отрицательной")
    check(data, "Нужно хотя бы одно наблюдение")
    symbols([r.name for r in data + probes])
    raw = spec["effects"]
    check(isinstance(raw, dict) and len(raw) <= 12)
    symbols(list(raw))
    effects = {}
    for name, pair in raw.items():
        if isinstance(pair, str):
            pair = [pair, "1"]
        check(isinstance(pair, list) and len(pair) == 2)
        env = Expressions(params)
        effect = Effect(*(affine(env.parse(expr), params) for expr in pair))
        check(
            not env.nonzero,
            "Ожидается нетривиальная разность или отношение",
        )
        effects[name] = effect
    anchors = spec.get("anchors", [])
    nuisance = spec.get("nuisance", [])
    symbols(anchors)
    symbols(nuisance)
    check(set(anchors) <= {r.name for r in data} and set(nuisance) <= set(spec["parameters"]))
    joint = spec.get("joint", [])
    symbols(joint)
    check(set(joint) <= set(effects))
    return Problem(
        tuple(spec["parameters"]),
        tuple(data),
        tuple(probes),
        effects,
        integer(spec, "budget", 1, 0, 20000),
        tuple(anchors),
        tuple(nuisance),
        tuple(joint),
    )


def portfolios(p):
    """Sort subsets deterministically. Charge by the supplied integer costs."""
    out = []
    stop = min(len(p.probes), p.budget)
    for size in range(stop + 1):
        if sum(sorted(q.cost for q in p.probes)[:size]) > p.budget:
            break
        check(comb(len(p.probes), size) <= 200000, "Сузьте бюджет планирования")
        for ids in combinations(range(len(p.probes)), size):
            cost = sum(p.probes[i].cost for i in ids)
            if cost <= p.budget:
                out.append((cost, size, ids))
                check(len(out) <= 50000, "Больше 50000 планов измерений")
    return sorted(out)


def paired(p, goal, ids):
    """An alternative world and a null world, consistent with the same data."""
    z = (Q(0),) * len(p.names)
    rows = []
    for label in ("alt", "null"):
        for r in p.data:
            row = r.row + z if label == "alt" else z + r.row
            rows.append(Band(f"{label}.{r.name}", row, r.fixed, r.y, r.width))
    rows.append(Band("null.effect", z + goal.top.row, goal.top.offset, Q(0), Q(0)))
    for i in ids:
        q = p.probes[i]
        a = q.form.row
        rows.append(Band("gap." + q.name, a + tuple(-v for v in a), Q(0), Q(0), 2 * q.width))
    return tuple(rows)


def joint_rows(p):
    return p.data + tuple(
        Band("null." + name, p.effects[name].top.row, p.effects[name].top.offset, Q(0), Q(0))
        for name in p.joint
    )
