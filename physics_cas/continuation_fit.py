"""Necessary and sufficient rational LP tests for continuous continuation."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil, floor

from .cone import maximize
from .conformal import point, split
from .contrast import dot
from .synthesis import vector
from .validated import UNIT, ZERO


@dataclass(frozen=True)
class Reading:
    target: bool
    x: Q | None
    low: Q
    high: Q
    center: Q | None = None


def _round(v, inner):
    # Keep tail coefficients exact. For analytic variables round inwards
    # for a witness, outwards for a necessary condition.
    n = 10**14
    return Q(ceil(Q(v.hi * n, UNIT)) if inner else floor(Q(v.lo * n, UNIT)), n)


def _times(a, q):
    k = point(q)
    return tuple(x * k for x in a)


def _plus(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


class Region:
    def __init__(self, mapping, profiles, law, extent, rows):
        self.law = law
        self.profiles = profiles
        self.map = mapping
        self.extent = extent
        self.end = extent * law.scale
        self.rows = rows
        self.tail = sorted(
            {r.x for r in rows if not r.target and r.x is not None and r.x > self.end}
        )
        self.n = len(profiles) + len(self.tail) + 1
        self.source = mapping.basis(profiles, law)
        self.z0, self.z1 = mapping.z(0), mapping.z(extent)
        self.common = []
        self._data()

    def _cut(self, label, v, tail=None, bound=0, spread=0):
        self.common.append(
            (label, v, tuple((tail or {}).get(x, Q(0)) for x in self.tail), -spread, Q(bound))
        )

    def _value(self, curves, z):
        return tuple(c.at(z) for c in curves)

    def _data(self):
        self._cut("sum+", (point(1),) * len(self.profiles), bound=1)
        self._cut("sum-", (point(-1),) * len(self.profiles), bound=-1)
        for idx, r in enumerate(self.rows):
            tail = {}
            if r.x is not None and r.x == 0:
                v = (point(1),) * len(self.profiles)
            elif r.target:
                if r.x is None:
                    v = _times(self._value(self.source[1], self.z0), -self.law.moment(1))
                else:
                    v = self._value(
                        [self.map.normalized(p) for p in self.profiles], self.map.z(r.x)
                    )
            elif r.x is None:
                v = _times(self._value(self.source[1], self.z0), -1)
            elif r.x > self.end:
                v = (ZERO,) * len(self.profiles)
                tail = {r.x: Q(1)}
            else:
                v = self._value(self.source[0], self.map.z(r.x / self.law.scale))
            low, high = r.low, r.high
            l, rhs = (low, high) if r.center is None else (r.center, r.center)
            self._cut(f"data{idx}+", v, tail, rhs, high - rhs)
            self._cut(f"data{idx}-", _times(v, -1), {x: -e for x, e in tail.items()}, -l, l - low)
        if not self.tail:
            return
        # Consecutive slopes of the polygonal tail must increase from
        # the analytic left derivative and remain nonpositive.
        last = self.end
        left = self._value(self.source[0], self.z1)
        previous = self._value(self.source[1], self.z1)
        prev = {}
        for i, x in enumerate(self.tail):
            t = 1 / (x - last)
            current = _times(left, -t) if not i else (ZERO,) * len(self.profiles)
            slope = {x: t}
            if i:
                slope[last] = -t
            self._cut(
                f"join{i}",
                _plus(previous, _times(current, -1)),
                {u: prev.get(u, 0) - slope.get(u, 0) for u in self.tail},
            )
            previous, prev, last = current, slope, x
        self._cut("decreasing", previous, prev)

    def _segments(self, level, shape):
        # Each element is one row of controls per profile.
        segments = [[c.controls(self.z0, self.z1) for c in self.source[shape]]]
        for _ in range(level):
            segments = [
                list(cols)
                for section in segments
                for cols in zip(*(split(a) for a in section), strict=True)
            ]
        return segments

    def constraints(self, level, inner):
        faces = {}
        for label, v, tail, spread, b in self.common:
            faces[label] = (tuple(_round(x, inner) for x in v) + tail + (spread,), b)
        for shape, sign in enumerate((-1, 1, -1)):
            for seg, controls in enumerate(self._segments(level, shape)):
                for i, values in enumerate(zip(*controls, strict=True)):
                    if not inner and i and i != len(controls[0]) - 1:
                        continue
                    v = tuple(_round(x if sign == 1 else -x, inner) for x in values)
                    if max(v) > 0:
                        faces[f"sign{shape}.{seg}.{i}"] = (v + (Q(0),) * (len(self.tail) + 1), Q(0))
        return faces

    def witness(self, x, level):
        w = x[: len(self.profiles)]
        return {
            "level": level,
            "weights": vector(w),
            "tail": vector(x[len(w) : -1]),
            "factor": str(x[-1]),
        }


def _lp(faces, n):
    columns = tuple(zip(*(row for row, _ in faces.values()), strict=True))
    bounds = [b for _, b in faces.values()]
    return maximize(columns, bounds, [Q(0)] * (n - 1) + [Q(-1)])


def lower(faces, answer, level):
    prices = {k: str(p) for k, p in zip(faces, answer.prices, strict=True) if p}
    return {
        "level": level,
        "kind": "LOWER" if answer.feasible else "EMPTY",
        "bound": str(-answer.value),
        "prices": prices,
    }


def fit(region, depth=3, eps=Q(1, 10**7)):
    best = cert = None
    for level in range(depth + 1):
        outer = region.constraints(level, False)
        answer = _lp(outer, region.n)
        if cert is None or not answer.feasible or -answer.value > Q(cert["bound"]):
            cert = lower(outer, answer, level)
        if not answer.feasible:
            if best is not None:
                raise ArithmeticError("Противоречие между внутренней и внешней областями")
            return {"status": "EXCLUDED", "necessary": cert}
        inner = region.constraints(level, True)
        point = _lp(inner, region.n)
        if point.feasible and (best is None or point.x[-1] < Q(best["factor"])):
            best = region.witness(point.x, level)
        if best is not None:
            a, b = Q(cert["bound"]), Q(best["factor"])
            if a > b:
                raise ArithmeticError("Несогласованные оценки множителя ошибок")
            if b - a <= eps and not a <= 1 < b:
                break
    status = (
        "EXCLUDED"
        if Q(cert["bound"]) > 1
        else ("WITNESS" if best and Q(best["factor"]) <= 1 else "UNRESOLVED")
    )
    return {"status": status, "necessary": cert, "sufficient": best}


def inspect(region, result, depth):
    c = result["necessary"]
    if type(c["level"]) is not int or not 0 <= c["level"] <= depth:
        raise ValueError("Проверьте глубину")
    faces = region.constraints(c["level"], False)
    prices = c["prices"]
    if not set(prices) <= set(faces) or any(Q(v) <= 0 for v in prices.values()):
        raise ValueError("Проверьте множители")
    y = [Q(prices.get(k, 0)) for k in faces]
    rhs = dot(y, (v for _, v in faces.values()))
    costs = [dot(y, col) for col in zip(*(r for r, _ in faces.values()), strict=True)]
    empty = c["kind"] == "EMPTY"
    if (
        c["kind"] not in ("EMPTY", "LOWER")
        or min(costs[:-1]) < 0
        or costs[-1] < (-1 if not empty else 0)
        or -rhs != Q(c["bound"])
        or rhs > 0
        or (empty and rhs == 0)
    ):
        raise ValueError("Неверное доказательство нижней границы")
    witness = result.get("sufficient")
    status = "EXCLUDED" if empty or -rhs > 1 else "UNRESOLVED"
    if witness is not None:
        level = witness["level"]
        if type(level) is not int or not 0 <= level <= depth:
            raise ValueError("Проверьте глубину")
        if len(witness["weights"]) != len(region.profiles) or len(witness["tail"]) != len(
            region.tail
        ):
            raise ValueError("Неверные размеры примера")
        x = list(map(Q, [*witness["weights"], *witness["tail"], witness["factor"]]))
        if (
            empty
            or min(x) < 0
            or x[-1] < -rhs
            or any(dot(row, x) > b for row, b in region.constraints(level, True).values())
        ):
            raise ValueError("Неверный пример кривой")
        if x[-1] <= 1:
            status = "WITNESS"
    if status != result["status"]:
        raise ValueError("Неподтверждённый вывод")
