"""Compile axial field actions and local interface data into positive monomials."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt

from .bridge_models import num
from .drive_models import integer
from .expressions import symbols
from .products import Band
from .waves_models import labels

AXES = "xyz"
TENSOR = tuple(t + i for t in "em" for i in AXES)


def check(ok, msg="Проверьте условия задачи optics"):
    if not ok:
        raise ValueError(msg)


def interval(raw, zero=False):
    if isinstance(raw, str):
        raw = [raw, raw]
    check(isinstance(raw, list) and len(raw) == 2)
    a, b = map(num, raw)
    check(a <= b and (a >= 0 if zero else a > 0))
    return a, b


def root_bounds(x):
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    if a * a == x.numerator and b * b == x.denominator:
        return Q(a, b), Q(a, b)
    scale = 10**96
    n = isqrt(x.numerator * scale**2 // x.denominator)
    return Q(n, scale), Q(n + 1, scale)


def admittance(r):
    return (1 - r) / (1 + r)


@dataclass(frozen=True)
class Record:
    name: str
    channel: str
    outer: tuple
    inner: tuple | None

    def pack(self):
        def encode(b):
            return list(map(str, b)) if b else None

        return [self.name, self.channel, encode(self.outer), encode(self.inner)]


def readings(name, row):
    check(isinstance(row, list) and len(row) >= 3 and isinstance(row[1], str))
    mode, token, *data = row
    if mode == "band":
        check(len(data) == 1)
        bounds = interval(data[0])
        return [Record(name, token, bounds, bounds)]
    check(mode in ("power", "power+", "power-") and len(data) == 3)
    pieces = token.split("/")
    check(len(pieces) <= 2 and all("." in v for v in pieces))
    y = pieces[0].partition(".")[2]
    check(y.startswith("Y") and all(v.partition(".")[2] == y for v in pieces))
    (il, ih), (rl, rh), (sl, sh) = interval(data[0]), interval(data[1], True), interval(data[2])
    check(sh <= 1 and rh < il * sl**2, "Нужна верхняя граница отражения строго меньше единицы")
    # I_return = I_incident s² r². s is a one-way power fraction in the lead.
    l, L = root_bounds(rl / (ih * sh**2))
    h, H = root_bounds(rh / (il * sl**2))
    check(H < 1, "Интервал отражения слишком близок к единице")

    def record(lo, hi, a, b):
        outer = (admittance(hi), admittance(lo))
        inner = (admittance(b), admittance(a)) if a <= b else None
        return Record(name, token, outer, inner)

    if mode == "power" and not rl:
        return [record(-H, H, -h, h)]
    plus = record(l, H, L, h)
    minus = record(-H, -l, -h, -L)
    return {"power": [plus, minus], "power+": [plus], "power-": [minus]}[mode]


@dataclass
class Model:
    name: str
    terms: tuple
    variables: list
    forms: dict

    def vector(self, token):
        pieces = token.split("/")
        check(
            1 <= len(pieces) <= 2 and all(v in self.forms for v in pieces),
            "Неизвестный канал " + token,
        )
        x = self.forms[pieces[0]]
        if len(pieces) == 1:
            return x
        return tuple(a - b for a, b in zip(x, self.forms[pieces[1]], strict=True))

    def rows(self, records, inner=False):
        return tuple(
            Band(r.name, self.vector(r.channel), *(r.inner if inner else r.outer)) for r in records
        )


def model(states, support, drivers, shared, free=False):
    """n_i=b_i/a, g_j=n_i n_k/n_j. No constitutive relation on the free tensor."""
    variables = []
    for state in states:
        local = ["a", "nx", "ny", "nz"] + (
            ["F" + t for t in TENSOR] if free else ["c_" + d for d in support if d not in shared]
        )
        variables.extend(state + "." + n for n in local)
    variables.extend("shared." + s for s in support if s in shared)
    forms = {}
    for state in states:
        prefix = state + "."

        def unit(key):
            return tuple(Q(v == key) for v in variables)

        def combine(*pairs):
            return tuple(sum((c * row[i] for c, row in pairs), Q(0)) for i in range(len(variables)))

        a = unit(prefix + "a")
        forms[prefix + "a"] = a
        n = {i: unit(prefix + "n" + i) for i in AXES}
        for i in AXES:
            j, k = AXES.replace(i, "")
            forms[prefix + "b" + i] = combine((1, a), (1, n[i]))
            forms[prefix + "N" + i + "s"] = n[i]
            forms[prefix + "Y" + i + "s"] = combine((2, a), (1, n[j]), (1, n[k]))
            g = combine((1, n[j]), (1, n[k]), (-1, n[i]))
            for tag in ("e" + i, "m" + i):
                row = combine((1, g), (1, unit(prefix + "F" + tag))) if free else g
                for d in support:
                    col = unit("shared." + d if d in shared else prefix + "c_" + d)
                    row = combine((1, row), (drivers[d].get(tag, 0), col))
                forms[prefix + tag] = row
                forms[prefix + "F" + tag] = combine((1, row), (-1, g))
        for i, j, k in permutations(AXES):
            e, m = forms[prefix + "e" + j], forms[prefix + "m" + k]
            forms[prefix + "N" + i + j] = combine((Q(1, 2), e), (Q(1, 2), m))
            forms[prefix + "Y" + i + j] = combine((Q(1, 2), e), (-Q(1, 2), m))
    name = "diagonal" if free else "+".join(support) or "metric"
    return Model(name, support, variables, forms)


@dataclass
class Problem:
    models: dict
    cases: list
    points: dict
    budget: int
    queries: dict
    opened: dict
    discovery: dict | None


def read(spec):
    required = {"states", "data"}
    check(
        isinstance(spec, dict)
        and required
        <= set(spec)
        <= required
        | {"drivers", "shared", "terms", "points", "queries", "budget", "opened", "discover"}
    )
    states = spec["states"]
    symbols(states)
    check(1 <= len(states) <= 4)
    drivers = spec.get("drivers", {})
    names = labels(drivers)
    check(len(names) <= 6 and not {"metric", "diagonal"} & set(names))
    for d in drivers.values():
        check(isinstance(d, dict) and d and set(d) <= set(TENSOR))
        check(all(integer(v, -4, 4) != 0 for v in d.values()))
    shared = spec.get("shared", [])
    symbols(shared)
    check(set(shared) <= set(names))
    order = integer(spec.get("terms", int(bool(names))), 0, min(3, len(names)))
    options = [
        model(states, subset, drivers, shared)
        for m in range(order + 1)
        for subset in combinations(names, m)
    ]
    options.append(model(states, (), drivers, shared, True))
    data = spec["data"]
    keys = labels(data)
    check(1 <= len(keys) <= 32)
    rows = []
    for k in keys:
        item = data[k]
        if isinstance(item, list) and item and item[0] == "difference":
            check(len(item) == 4 and isinstance(item[1], str) and item[1].count("/") == 1)
            delta = item[2]
            check(isinstance(delta, list) and len(delta) == 2)
            lo, hi = map(num, delta)
            check(lo <= hi)
            a, b = interval(item[3])
            lower = [1 + lo / v for v in (a, b)]
            upper = [1 + hi / v for v in (a, b)]
            check(min(lower) > 0)
            outer = (min(lower), max(upper))
            inner = (max(lower), min(upper)) if max(lower) <= min(upper) else None
            rows.append([Record(k, item[1], outer, inner)])
            rows.append([Record(k + ".reference", item[1].split("/")[1], (a, b), (a, b))])
        else:
            rows.append(readings(k, item))
    check(sum(len(r) > 1 for r in rows) <= 7, "Не более семи отражений с неизвестным знаком")
    cases = list(product(*rows))
    discovery = None
    if "discover" in spec:
        from .optics_discover import discover, extend

        check(not {"drivers", "shared", "terms"} & set(spec))
        discovery = discover(
            options[0], options[-1], cases, TENSOR, integer(spec["discover"], 1, 3)
        )
        extend(discovery, states, cases, model)
        laws = discovery["candidates"]
        check(
            len(laws) <= 32,
            "Осталось более 32 направлений. Уточните измерения или уменьшите discover",
        )
        options[1:1] = [model(states, (d,), laws, []) for d in laws]
    models = {m.name: m for m in options}
    check(len(models) * len(cases) <= 512, "Слишком много сочетаний знаков и поправок")
    queries = spec.get("queries", {})
    check(len(labels(queries)) <= 12 and all(isinstance(x, str) for x in queries.values()))
    points = {}
    raw = spec.get("points", {})
    for name in labels(raw):
        v = raw[name]
        check(isinstance(v, list) and len(v) == 3 and isinstance(v[0], str))
        eta = num(v[1])
        check(eta >= 1)
        points[name] = (v[0], eta, integer(v[2], 1, 10000))
    check(len(points) <= 12 and not set(keys) & set(points))
    for token in [
        *(r[0].channel for r in rows),
        *queries.values(),
        *(v[0] for v in points.values()),
    ]:
        options[0].vector(token)
    opened = spec.get("opened", {})
    check(set(labels(opened)) <= set(points) and ("opened" not in spec or opened))
    opened = {k: num(v) for k, v in opened.items()}
    check(all(v > 0 for v in opened.values()))
    return Problem(
        models, cases, points, integer(spec.get("budget", 0), 0, 10000), queries, opened, discovery
    )
