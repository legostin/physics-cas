"""Calibrated interventions on x'' = -A x + B u with a constant drive."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations

from .bridge_models import num
from .expressions import symbols
from .repair_models import Band


def check(ok, message="Проверьте модель или свидетельство feedback"):
    if not ok:
        raise ValueError(message)


def vector(raw, n):
    check(isinstance(raw, list) and len(raw) == n)
    return tuple(map(num, raw))


def unit(n, i):
    return tuple(Q(int(j == i)) for j in range(n))


def channel(x, u, w):
    # Readout of the negative acceleration.
    return tuple(a * v for a in w for v in (*x, *(-y for y in u)))


@dataclass(frozen=True)
class Probe:
    name: str
    row: tuple
    width: Q
    cost: int


@dataclass(frozen=True)
class Forecast:
    name: str
    time: Q
    x: tuple
    v: tuple
    drive: tuple
    readout: tuple


@dataclass(frozen=True)
class System:
    fields: tuple
    inputs: tuple
    names: tuple
    edges: tuple
    data: tuple
    probes: tuple
    forecasts: tuple
    budget: int
    order: int

    @property
    def ids(self):
        return tuple(range(len(self.names)))

    def index(self, i, j):
        return i * (len(self.fields) + len(self.inputs)) + j

    def options(self):
        result = []
        for count in range(min(self.budget, len(self.probes)) + 1):
            for ids in combinations(range(len(self.probes)), count):
                cost = sum(self.probes[i].cost for i in ids)
                if cost <= self.budget:
                    result.append((cost, count, ids))
                    check(len(result) <= 256, "Слишком много комбинаций проб")
        return sorted(result)


def read(spec):
    required = {"fields", "data", "limit"}
    check(
        isinstance(spec, dict)
        and required <= set(spec) <= required | {"inputs", "probes", "forecasts", "budget", "order"}
    )
    fields = spec["fields"]
    inputs = spec.get("inputs", [])
    check(isinstance(fields, list) and isinstance(inputs, list))
    symbols([*fields, *inputs])
    n, m = len(fields), len(inputs)
    check(2 <= n <= 3 and m <= 3)
    limit = num(spec["limit"])
    check(limit > 0)
    names = []
    edges = []
    for i, target in enumerate(fields):
        for j, source in enumerate([*fields, *inputs]):
            if j < n and i != j:
                edges.append(len(names))
            names.append(("A" if j < n else "B") + f"[{target},{source}]")
    labels = []
    data, probes, forecasts = [], [], []
    for key, cap in (("data", 64), ("probes", 12), ("forecasts", 16)):
        raw = spec.get(key, [])
        check(isinstance(raw, list) and len(raw) <= cap)
        for row in raw:
            check(isinstance(row, list) and len(row) == 6)
            label, *values = row
            labels.append(label)
            if key == "forecasts":
                t, x, v, u, w = values
                forecasts.append(
                    Forecast(label, num(t), vector(x, n), vector(v, n), vector(u, m), vector(w, n))
                )
                continue
            x, u, w, r, s = values
            form = channel(vector(x, n), vector(u, m), vector(w, n))
            check(any(form), "Пустой канал измерения")
            if key == "data":
                check(num(s) >= 0)
                data.append(Band(label, form, Q(0), num(r), num(s)))
            else:
                check(type(s) is int and 1 <= s <= 10000 and num(r) >= 0)
                probes.append(Probe(label, form, num(r), s))
    symbols(labels)
    check(data)
    for i, name in enumerate(names):
        data.append(Band(name, unit(len(names), i), Q(0), Q(0), limit))
    budget = spec.get("budget", 1)
    order = spec.get("order", 10)
    check(type(budget) is int and 0 <= budget <= 100000)
    check(type(order) is int and 1 <= order <= 32)
    return System(
        tuple(fields),
        tuple(inputs),
        tuple(names),
        tuple(edges),
        tuple(data),
        tuple(probes),
        tuple(forecasts),
        budget,
        order,
    )
