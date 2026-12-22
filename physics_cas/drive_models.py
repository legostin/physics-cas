"""Collocated causal sources and sensors derived from a quadratic action."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations

import sympy as sp

from .bridge_models import num
from .expressions import symbols
from .passive_models import vector


def check(ok, msg="Проверьте постановку drive или её свидетельство"):
    if not ok:
        raise ValueError(msg)


def integer(v, lo, hi):
    check(type(v) is int and lo <= v <= hi)
    return v


def encode(mat):
    return [[str(v) for v in r] for r in mat.tolist()]


def matrix(raw, h, w):
    check(isinstance(raw, list) and len(raw) == h)
    return sp.Matrix([vector(r, w) for r in raw])


@dataclass(frozen=True)
class Action:
    name: str
    mass: sp.Matrix
    stiffness: sp.Matrix
    ports: sp.Matrix
    lag: Q

    def input(self):
        return {
            "name": self.name,
            "mass": encode(self.mass),
            "stiffness": encode(self.stiffness),
            "ports": encode(self.ports),
            "lag": str(self.lag),
        }

    def moments(self, length):
        # The same C defines both the force C^T u and the output C x.
        m = self.mass.inv()
        a = m * self.stiffness
        prev = sp.zeros(*self.ports.T.shape)
        current = m * self.ports.T
        result = []
        for _ in range(length):
            y = self.ports * current
            check(y == y.T)
            result.append(y)
            prev, current = current, a * current - self.lag * prev
        return result


def action(raw, p):
    check(isinstance(raw, dict) and set(raw) == {"name", "mass", "stiffness", "ports", "lag"})
    symbols([raw["name"]])
    n = integer(len(raw["mass"]), p, 6)
    w = matrix(raw["mass"], n, n)
    s = matrix(raw["stiffness"], n, n)
    c = matrix(raw["ports"], p, n)
    lag = num(raw["lag"])
    check(
        w == w.T and all(w[:i, :i].det() > 0 for i in range(1, n + 1)),
        "Нужна симметричная положительно определённая матрица mass",
    )
    check(lag > 0 and s == s.T and c.rank() == p)
    return Action(raw["name"], w, s, c, lag)


@dataclass(frozen=True)
class Device:
    label: str
    group: str
    cost: int
    direction: tuple = ()
    time: int | None = None


@dataclass(frozen=True)
class Study:
    channels: tuple
    filters: tuple
    samples: int
    error: Q
    strength: Q
    models: tuple
    devices: tuple
    budget: int
    data: dict

    @property
    def size(self):
        return len(self.channels)

    def plans(self):
        all_sets = []
        for count in range(1, min(self.budget, len(self.devices)) + 1):
            for subset in combinations(self.devices, count):
                cost = sum(d.cost for d in subset)
                if cost <= self.budget and any(d.direction for d in subset):
                    # A monitor without a corresponding driven experiment is redundant.
                    groups = {d.group for d in subset if d.direction}
                    if all(d.group in groups for d in subset):
                        all_sets.append((cost, count, tuple(d.label for d in subset)))
                        check(len(all_sets) <= 96, "Слишком много планов")
        return sorted(all_sets)


def read(spec):
    required = {"channels", "samples", "error", "runs"}
    check(
        isinstance(spec, dict)
        and required
        <= set(spec)
        <= required | {"models", "filters", "strength", "monitors", "budget", "data"}
    )
    channels = spec["channels"]
    p = integer(len(symbols(channels)), 2, 4)
    steps = integer(spec["samples"], 2, 20)
    error = num(spec["error"])
    strength = num(spec.get("strength", "1"))
    check(error >= 0 and strength >= 0)
    raw = spec.get("filters", {})
    check(isinstance(raw, dict) and set(raw) <= set(channels))
    filters = []
    for c in channels:
        f = raw.get(c, ["1"])
        row = vector(f, integer(len(f), 1, 12))
        check(any(row[:steps]), "Фильтр задерживает весь доступный сигнал")
        filters.append(row)
    raw = spec.get("models", [])
    check(isinstance(raw, list) and len(raw) <= 6)
    models = tuple(action(m, p) for m in raw)
    symbols([m.name for m in models])
    devices = []
    groups = set()
    for key in ("runs", "monitors"):
        raw = spec.get(key, [])
        check(isinstance(raw, list) and len(raw) <= 10 and (key != "runs" or raw))
        for line in raw:
            check(isinstance(line, list) and len(line) == 4)
            label, group, setting, cost = line
            symbols([group])
            integer(cost, 1, 10000)
            if key == "runs":
                v = vector(setting, p)
                check(any(v))
                groups.add(group)
                devices.append(Device(label, group, cost, v))
            else:
                check(group in groups)
                devices.append(Device(label, group, cost, time=integer(setting, 0, steps - 1)))
    symbols([d.label for d in devices])
    check(len(devices) <= 10)
    budget = integer(spec.get("budget", 1), 0, 100000)
    observed = spec.get("data", {})
    check(isinstance(observed, dict) and set(observed) <= {d.label for d in devices})
    data = {}
    for d in devices:
        if d.label not in observed:
            continue
        raw = observed[d.label]
        if d.direction:
            check(isinstance(raw, list) and len(raw) == steps)
            data[d.label] = tuple(x for vals in raw for x in vector(vals, p))
        else:
            data[d.label] = (num(raw),)
    check(data or len(models) >= 2, "Нужны данные или как минимум две модели")
    return Study(
        tuple(channels),
        tuple(filters),
        steps,
        error,
        strength,
        models,
        tuple(devices),
        budget,
        data,
    )
