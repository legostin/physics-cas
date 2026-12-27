"""Compile a common calibration drift into affine signals and quadratic nuisance columns."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product

from .contrast import dot
from .expressions import symbols
from .levels_models import difference, number, pair
from .reciprocity_modes import generate


def check(test, message="Проверьте условия reciprocity"):
    if not test:
        raise ValueError(message)


def vector(raw, fields):
    check(isinstance(raw, dict) and raw.keys() <= set(fields))
    return tuple(number(raw.get(k, 0)) for k in fields)


def features(x, y, indices, sym):
    return tuple(x[i] * y[j] + (x[j] * y[i] if i != j and sym else 0) for i, j in indices)


def at(poly, t):
    v = Q(0)
    for x in reversed(poly):
        v = v * t + x
    return v


@dataclass(frozen=True)
class Probe:
    name: str
    contrast: tuple
    columns: tuple
    value: Q
    width: Q

    def residuals(self, segment):
        return tuple(
            (self.value - 2 * dot(v, self.contrast[0]), -2 * dot(v, self.contrast[1]))
            for v in segment
        )


@dataclass(frozen=True)
class Study:
    probes: tuple
    targets: dict
    fields: tuple
    indices: tuple
    symmetric: bool
    varies: bool
    depth: int
    generator: dict


def parse(spec):
    required = {"fields", "bodies", "sources", "pairs", "targets"}
    check(isinstance(spec, dict))
    core = {"geometry"} if "geometry" in spec else required
    check(
        core
        <= spec.keys()
        <= core
        | {"depth", "symmetric", "widths", "opened"}
        | ({"shift", "free_signals"} if core == required else set())
    )
    if "geometry" in spec:
        raw, info = generate(spec["geometry"])
    else:
        raw, info = spec, {}
    for key in ("fields", "sources"):
        symbols(raw[key])
    for key in ("bodies", "pairs", "targets"):
        check(isinstance(raw[key], dict))
        symbols(list(raw[key]))
    fields = tuple(raw["fields"])
    free = raw.get("free_signals", [])
    symbols(free)
    check(set(free) < set(fields))
    unmeasured = tuple(fields.index(k) for k in free)
    sources = sorted(raw["sources"])
    check(
        1 <= len(fields) <= 4
        and 1 <= len(sources) <= 10
        and len(raw["bodies"]) <= 48
        and 1 <= len(raw["pairs"]) <= 96
        and 1 <= len(raw["targets"]) <= 16
    )
    check(all("__" not in k for k in [*sources, *raw["pairs"]]))
    values = {k: vector(v, fields) for k, v in raw["bodies"].items()}
    drift = raw.get("shift", {})
    check(
        isinstance(drift, dict) and drift.keys() <= values.keys() and set(sources) <= values.keys()
    )
    slopes = {k: vector(drift.get(k, {}), fields) for k in values}
    links = {k: pair(v, values) for k, v in sorted(raw["pairs"].items())}
    targets = {}
    for k, t in sorted(raw["targets"].items()):
        if isinstance(t, dict):
            t = [t, t]
        check(isinstance(t, list) and len(t) == 2)
        targets[k] = tuple(vector(x, fields) for x in t)
        check(not any(r[j] for r in targets[k] for j in unmeasured))
    d = spec.get("depth", 2)
    sym = spec.get("symmetric", True)
    check(type(d) is int and 0 <= d <= 5 and type(sym) is bool)
    slots = range(len(fields))
    idx = tuple(combinations_with_replacement(slots, 2) if sym else product(slots, repeat=2))
    labels = {s + "__" + k: (s, k) for s, k in product(sources, links)}
    bands = spec.get("opened")
    check("opened" not in spec or isinstance(bands, dict))
    widths = spec.get("widths", dict.fromkeys(labels, 1))
    check(isinstance(widths, dict) and widths and widths.keys() <= labels.keys())
    w = {k: number(t) for k, t in widths.items()}
    check(min(w.values()) > 0)
    if bands is not None:
        check(bands and bands.keys() <= w.keys())
        for v in bands.values():
            check(isinstance(v, list) and len(v) == 2)
        w = {k: number(v[1]) for k, v in bands.items()}
        check(min(w.values()) > 0)
    check(len(w) <= 256)
    probes = []
    for name in sorted(w):
        s, key = labels[name]
        i, j = links[key]
        u, v = difference(values[i], values[j]), difference(slopes[i], slopes[j])
        x, y = values[s], slopes[s]

        def f(a, b):
            return features(a, b, idx, sym)

        middle = tuple(a + b for a, b in zip(f(u, y), f(v, x), strict=True))
        coeff = tuple(zip(f(u, x), middle, f(v, y), strict=True))
        coeff += tuple((2 * u[j], 2 * v[j], Q(0)) for j in unmeasured)
        probes.append(
            Probe(
                name, (u, v), coeff, number(bands[name][0]) if bands is not None else Q(0), w[name]
            )
        )
    varies = any(any(p.contrast[1]) or any(a or b for _, a, b in p.columns) for p in probes)
    return Study(
        tuple(probes), targets, fields, idx + tuple((j,) for j in unmeasured), sym, varies, d, info
    )
