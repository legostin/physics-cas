"""Validated clock phases and elimination of an unknown baseline or affine drift."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, lcm

from .levels_models import number
from .tone_circle import Cut, audit_envelope, check, direction, envelope, rotate

UNIT = 10**10
PI = Q("3.14159265358979323846")


@lru_cache(maxsize=4096)
def trig(turns):
    """Reduce to |x| < 1, approximate both functions to order 16.
    The final number bounds the Euclidean error of the two coefficients.
    """
    quarter = round(4 * turns)
    if 4 * turns == quarter:
        return (*rotate(Q(1), Q(0), quarter % 4), Q(0))
    x = 2 * PI * (turns - Q(quarter, 4))
    check(abs(x) < 1)
    c, s = Q(1), Q(0)
    v = Q(1)
    for j in range(1, 17):
        v *= x / j
        if j % 2:
            s += v * (-1) ** (j // 2)
        else:
            c += v * (-1) ** (j // 2)
    c, s = rotate(Q(round(UNIT * c), UNIT), Q(round(UNIT * s), UNIT), quarter % 4)
    # Each remainder is at most 1/17!, plus < 10^-20 from the pi
    # approximation, plus half a unit from rounding to the nearest grid.
    return c, s, Q(2, UNIT)


def parse_rows(readings, period, jitter):
    check(isinstance(readings, list) and 2 <= len(readings) <= 512 and period > 0 and jitter >= 0)
    samples = []
    for row in readings:
        check(isinstance(row, list) and len(row) in (3, 5))
        t, y, w, *gate = map(number, row)
        start, end = gate or (t, t)
        check(start <= t <= end and w > 0)
        c, s, e = trig((t % period) / period)
        # An arbitrary non-negative time weighting inside the exposure.
        width = max(end - t, t - start) + jitter
        err = ceil(UNIT * (e + Q(44, 7) * width / period))
        samples.append((t, y, w, c, s, Q(err, UNIT)))
    return tuple(sorted(samples))


@dataclass
class Feasible:
    intercept: Q
    slope: Q
    margin: Q


@dataclass
class Empty:
    # Ordered pairs (high, low, positive weight).
    pairs: list


def test(t, l, u, drift):
    if not drift or t[0] == t[-1]:
        i, j = min(range(len(t)), key=u.__getitem__), max(range(len(t)), key=l.__getitem__)
        if u[i] < l[j]:
            return Empty([(i, j, 1)])
        return Feasible(Q(u[i] + l[j], 2), Q(0), Q(u[i] - l[j], 2))

    # For each earlier/later pair, the offset intervals restrict
    # the possible slopes. A conflict combines at most two pairs.
    low = high = None
    for j in range(len(t)):
        if l[j] > u[j]:
            return Empty([(j, j, 1)])
        for i in range(j):
            dt = t[j] - t[i]
            if not dt:
                if l[j] > u[i]:
                    return Empty([(i, j, 1)])
                if l[i] > u[j]:
                    return Empty([(j, i, 1)])
                continue
            a, b = l[j] - u[i], u[j] - l[i]
            if low is None or a * low[1] > low[0] * dt:
                low = (a, dt, i, j)
            if high is None or b * high[1] < high[0] * dt:
                high = (b, dt, j, i)
    x, y = Q(*low[:2]), Q(*high[:2])
    if x > y:
        return Empty([(*low[2:], high[1]), (*high[2:], low[1])])
    v = (x + y) / 2
    a = max(k - v * s for k, s in zip(l, t, strict=True))
    b = min(k - v * s for k, s in zip(u, t, strict=True))
    check(a <= b)
    return Feasible((a + b) / 2, v, (b - a) / 2)


class Series:
    def __init__(self, samples, drift):
        ts = lcm(*(s[0].denominator for s in samples))
        scale = lcm(*(v.denominator for row in samples for v in row[1:]))
        check(max(ts.bit_length(), scale.bit_length()) <= 2048)
        self.times = [int(row[0] * ts) for row in samples]
        self.rows = [tuple(int(v * scale) for v in row[1:]) for row in samples]
        self.scale = scale
        self.ts = ts
        self.drift = drift
        self.recipes = {}
        self.null = test(
            self.times, [y - w for y, w, *_ in self.rows], [y + w for y, w, *_ in self.rows], drift
        )

    def compose(self, pairs):
        c = s = h = eps = 0
        for i, j, k in pairs:
            y, w, a, b, z = self.rows[i]
            Y, W, A, B, Z = self.rows[j]
            c += k * (a - A)
            s += k * (b - B)
            h += k * (y - Y + w + W)
            eps += k * (z + Z)
        check(not self.drift or not sum(k * (self.times[i] - self.times[j]) for i, j, k in pairs))
        row = Cut.normalized(c, s, h, eps)
        self.recipes.setdefault(row, tuple(pairs))
        return row

    def probe(self, dir, r, sign):
        x, y, z = dir
        a, b = r.numerator, r.denominator
        l, u = [], []
        for value, w, c, s, e in self.rows:
            mid = value * a * z - (c * x + s * y) * b
            half = (w * a + sign * e * b) * z
            l.append(mid - half)
            u.append(mid + half)
        choice = test(self.times, l, u, self.drift)
        if isinstance(choice, Empty):
            cut = self.compose(choice.pairs)
            check(cut.at(dir, sign) > r)
            return cut
        scale = self.scale * z * (a if a else b)
        return {
            "units": "absolute" if a else "per_amplitude",
            "offset": str(choice.intercept / scale),
            "drift": str(choice.slope * self.ts / scale),
            "margin": str(choice.margin / scale),
        }


def solve(rows, precision):
    output = {}
    for name, sign in (("outer", 1), ("inner", -1)):
        obj = envelope(rows, sign, precision)
        audit_envelope(rows, sign, obj)
        output[name] = obj
    return output


def reduce_series(series, precision):
    check(
        isinstance(series.null, Feasible) and series.null.margin > 0,
        "Для поиска верхней границы нужна строго допустимая нулевая амплитуда",
    )
    rows = set()
    for j in range(4):
        answer = series.probe(direction(j, Q(0)), Q(0), 1)
        if isinstance(answer, Cut):
            rows.add(answer)
    for _ in range(256):
        ordered = sorted(rows)
        check(len(ordered) <= 512, "Слишком много контрастов")
        results = solve(ordered, precision)
        evidence = {}
        for key, sign in (("outer", 1), ("inner", -1)):
            case = results[key]
            w = case["witness"]
            ans = series.probe(direction(w["quadrant"], Q(w["t"])), Q(case["reciprocal"][1]), sign)
            if isinstance(ans, Cut):
                check(ans not in ordered)
                rows.add(ans)
            else:
                evidence[key] = ans
        if len(evidence) == 2:
            return ordered, results, evidence
    raise ValueError("Не удалось сжать ограничения до заданной точности")
