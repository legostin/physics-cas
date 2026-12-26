"""Small grammar of geometric actions and their common local matter derivatives."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

import sympy as sp

from .contrast import dot
from .expressions import Expressions, symbols
from .levels_models import difference, interval, number, pair, scale


def check(ok, message="Проверьте постановку задачи origin"):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Geometry:
    n: int
    minus: int
    powers: tuple

    @property
    def axis(self):
        return (self.n - 2 * self.minus, *self.powers)

    @property
    def norm(self):
        return 2 * self.n + self.axis[0] ** 2

    @property
    def label(self):
        return f"d{self.n}m{self.minus}_" + "_".join(
            ("n" + str(-v) if v < 0 else str(v)) for v in self.powers
        )

    @property
    def count(self):
        # For a sector count chosen growing and *unchosen* shrinking directions.
        # Their total is minus + power. Include both orientations unless identical.
        return (2 if any(self.axis) else 1) * prod(
            comb(self.n, self.minus + v) for v in (0, *self.powers)
        )

    def describe(self, sectors):
        inc = self.n - self.minus
        return {
            "profile": [1] * inc + [-1] * self.minus,
            "volume": self.axis[0],
            "powers": dict(zip(sectors, self.powers, strict=True)),
            "one_wrapping": {
                k: list(range(1, v + 1) if v > 0 else range(inc + 1, inc - v + 1))
                for k, v in zip(sectors, self.powers, strict=True)
            },
            "multiplicity": self.count,
            "jordan_kinetic": self.n - self.axis[0] ** 2,
            "einstein_kinetic": str(Q(self.norm, 2)),
        }


def generate(dims, sectors):
    for n in sorted(dims):
        for m in range(n // 2 + 1):
            for v in product(range(-m, n - m + 1), repeat=len(sectors)):
                if n == 2 * m and v < tuple(-x for x in v):
                    continue
                yield Geometry(n, m, v)


@dataclass(frozen=True)
class Test:
    source: str
    numerator: tuple
    mean: tuple
    positive: tuple

    def coefficients(self, geometry, charges):
        a = Q(4, geometry.norm) * charges[self.source]
        return (a * dot(self.numerator, geometry.axis), a * dot(self.mean, geometry.axis))


@dataclass(frozen=True)
class Problem:
    dims: tuple
    sectors: tuple
    slopes: dict
    bodies: dict
    tests: dict
    observed: dict
    targets: tuple
    opened: dict
    overlap: tuple
    selected: tuple
    required: tuple
    attractive: tuple

    def catalogue(self):
        for g in generate(self.dims, self.sectors):
            if all(g.axis[j] for j in self.required) and (
                not self.selected or g.label in self.selected
            ):
                yield g


def tangent(cfg, sectors):
    names = symbols(["volume", *sectors])
    result = {}
    for k, v in sorted(cfg.items()):
        env = Expressions(names)
        expr = env.parse(v)
        check(not env.nonzero)
        poly = sp.Poly(expr, *names, domain=sp.QQ)
        check(
            poly.total_degree() <= 1 and not poly.TC(),
            "В отклике ожидается однородная линейная форма",
        )
        result[k] = tuple(Q(poly.coeff_monomial(x)) for x in names)
    return result


def parse(spec):
    needed = {"dimensions", "sectors", "slopes", "bodies", "observations", "targets"}
    check(
        isinstance(spec, dict)
        and needed
        <= spec.keys()
        <= needed | {"required", "overlap", "opened", "select", "simulate", "attractive"}
    )
    dims = spec["dimensions"]
    sectors = spec["sectors"]
    check(
        isinstance(dims, list)
        and dims
        and all(type(n) is int and 1 <= n <= 12 for n in dims)
        and len(set(dims)) == len(dims)
    )
    check(isinstance(sectors, list) and 1 <= len(sectors) <= 6)
    names = ["volume", *sectors]
    symbols(names)
    limit = sum((1 + n // 2) * (1 + n) ** len(sectors) for n in dims)
    check(limit <= 30000, "Слишком много вариантов геометрии")
    required = spec.get("required", [])
    symbols(required)
    check(set(required) <= set(names))
    selected = spec.get("select", [])
    check(
        isinstance(selected, list)
        and all(isinstance(s, str) for s in selected)
        and len(set(selected)) == len(selected)
        and ("select" not in spec or 1 <= len(selected) <= 64)
    )
    for k in ("slopes", "bodies", "observations", "targets"):
        check(isinstance(spec[k], dict) and 1 <= len(spec[k]) <= 48)
        symbols(list(spec[k]))
    check(not spec["observations"].keys() & spec["targets"].keys())
    check(not {"overlap", "positive"} & (spec["observations"].keys() | spec["targets"].keys()))
    slopes = tangent(spec["slopes"], sectors)
    bodies = {}
    for name, raw in sorted(spec["bodies"].items()):
        check(isinstance(raw, dict) and raw.keys() <= slopes.keys())
        weights = [number(raw.get(k, "0")) for k in slopes]
        # Every rest mass or transition energy transforms by B^(-1/2).
        row = [dot(col, weights) for col in zip(*slopes.values(), strict=True)]
        row[0] -= Q(1, 2)
        bodies[name] = tuple(row)

    tests = {}
    for key, r in sorted((spec["observations"] | spec["targets"]).items()):
        check(isinstance(r, dict) and r.get("source") in bodies)
        check(("band" in r) == (key in spec["observations"]))
        kind = r.keys() - {"band", "source", "scale"}
        multiplier = number(r.get("scale", "1"))
        check(multiplier > 0)
        if kind == {"pair"}:
            a, b = pair(r["pair"], bodies)
            top = difference(bodies[a], bodies[b])
            bottom = scale(Q(1, 2), difference(bodies[a], scale(-1, bodies[b])))
            positive = (a, b)
        else:
            ref = r.get("reference")
            check(ref in bodies)
            positive = (ref,)
            bottom = bodies[ref]
            if kind == {"reference", "variation"}:
                check(r["variation"] in slopes)
                top = scale(-1, slopes[r["variation"]])
            elif kind == {"reference", "difference"}:
                a, b = pair(r["difference"], bodies)
                top = difference(bodies[a], bodies[b])
            else:
                check(kind == {"reference", "delay"} and r["delay"] is True)
                top = scale(-2, bottom)
        tests[key] = Test(r["source"], scale(multiplier, top), bottom, positive)

    obs = {k: interval(v["band"]) for k, v in sorted(spec["observations"].items())}
    opened = spec.get("opened", {})
    check(
        isinstance(opened, dict)
        and ("opened" not in spec or opened)
        and opened.keys() <= spec["targets"].keys()
    )
    overlap = interval(spec.get("overlap", ["1", "1"]))
    check(0 <= overlap[0] <= overlap[1] <= 1)
    attractive = spec.get("attractive", {})
    check(isinstance(attractive, dict) and attractive.keys() <= bodies.keys())
    for row in attractive.values():
        symbols(row)
        check(row and set(row) <= bodies.keys())
    return Problem(
        tuple(sorted(dims)),
        tuple(sectors),
        slopes,
        bodies,
        tests,
        obs,
        tuple(sorted(spec["targets"])),
        {k: interval(v) for k, v in sorted(opened.items())},
        overlap,
        tuple(selected),
        tuple(names.index(k) for k in required),
        tuple(sorted((s, k) for s, row in attractive.items() for k in row)),
    )
