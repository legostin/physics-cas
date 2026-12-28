"""Test a transferred oscillation with one unknown level in the receiving instrument."""

from dataclasses import dataclass, replace
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor

from .dual_scale import minimize
from .holdout_wave import Band, cover


def check(ok, msg="Проверьте постановку задачи relay"):
    if not ok:
        raise ValueError(msg)


def scale(interval, x):
    a, b = interval.low * x, interval.high * x
    return Band(min(a, b), max(a, b))


@dataclass(frozen=True)
class Signal:
    wave: object
    response: Q
    drift: Q = Q(0)

    @property
    def curvature(self):
        return abs(self.response) * self.wave.curvature

    def point(self, t):
        b = self.drift * (t - self.wave.reference)
        if not self.response:
            return Band(b, b)
        s = scale(self.wave.point(t), self.response)
        return Band(s.low + b, s.high + b)


@dataclass(frozen=True)
class Extrema:
    """lo..hi encloses the range. a bounds the minimum above and b the maximum below."""

    lo: Q
    hi: Q
    a: Q
    b: Q

    def transform(self, x):
        if x >= 0:
            return Extrema(x * self.lo, x * self.hi, x * self.a, x * self.b)
        return Extrema(x * self.hi, x * self.lo, x * self.b, x * self.a)

    def record(self):
        return list(map(str, (self.lo, self.hi, self.a, self.b)))


@lru_cache(maxsize=16384)
def trace(signal, l, h, tol):
    z = cover(signal, l, h, tol)
    grid = 10**12
    return Extrema(
        Q(floor(grid * z.outer.low), grid),
        Q(ceil(grid * z.outer.high), grid),
        Q(ceil(grid * z.at_a.high), grid),
        Q(floor(grid * z.at_b.low), grid),
    )


def faces(rows, extrema, every, inner):
    # (lower on the fitted intercept, upper on it, slope in the gate multiplier).
    out = {}
    for key, r in rows.items():
        t = extrema[key]
        if every:
            high, low = (t.lo, t.hi) if inner else (t.a, t.b)
        else:
            high, low = (t.b, t.a) if inner else (t.hi, t.lo)
        out[key] = (r.y - r.rounding - high, r.y + r.rounding - low, r.sigma)
    return out


def minimum(rows):
    lines = []
    for l, h, w in rows.values():
        lines.extend([((1,), (), w, l), ((-1,), (), w, -h)])
    result = minimize(lines, 1)
    return result.scale, result.free[0]


def level(rows, k):
    l, i = max((p - k * w, key) for key, (p, _, w) in rows.items())
    h, j = min((q + k * w, key) for key, (_, q, w) in rows.items())
    return {"offset": [str(l), str(h)], "active": [i, j], "gap": str(max(Q(0), l - h))}


def decision(rows, extrema, gates, every=False):
    outer, inner = (faces(rows, extrema, every, flag) for flag in (False, True))
    lo, _ = minimum(outer)
    hi, point = minimum(inner)
    check(lo <= hi)
    tests = {}
    for k in gates:
        a, b = level(outer, k), level(inner, k)
        check((Q(a["gap"]) > 0) == (k < lo) and (Q(b["gap"]) > 0) == (k < hi))
        tests[str(k)] = {
            "outer": a,
            "inner": b,
            "status": "refuted" if k < lo else "possible" if k >= hi else "unresolved",
        }
    return {"required": [str(lo), str(hi)], "level_at_upper": str(point), "gates": tests}


def drifted(signal, rows, extrema, gates, tolerance):
    """Necessary LP allowing independent choices of signal and drift time.

    Also check an explicit slope by enclosing the combined signal on each window.
    """
    results = []
    ids = list(rows)
    for sign in (-1, 1):
        lines = []
        for key, r in rows.items():
            l, h = sign * (r.l - signal.wave.reference), sign * (r.r - signal.wave.reference)
            t = extrema[key]
            lines.extend(
                [
                    ((1,), (max(l, h),), r.sigma, r.y - r.rounding - t.hi),
                    ((-1,), (-min(l, h),), r.sigma, -r.y - r.rounding + t.lo),
                ]
            )
        sol = minimize(lines, 1)
        results.append(
            {
                "sign": sign,
                "lower": str(sol.scale),
                "slope": str(sign * sol.weights[0]),
                "dual": [[ids[i // 2], i % 2, str(price)] for i, price in sol.prices.items()],
            }
        )
    branch = min(results, key=lambda b: Q(b["lower"]))
    drift = Q(branch["slope"])
    w = replace(signal, drift=drift)
    other = {i: trace(w, r.l, r.r, tolerance) for i, r in rows.items()}
    upper, level = minimum(faces(rows, other, False, True))
    lower = Q(branch["lower"])
    check(lower <= upper)
    return {
        "required": [str(lower), str(upper)],
        "branches": results,
        "slope": str(drift),
        "level_at_upper": str(level),
        "gates": {
            str(k): "refuted" if k < lower else "possible" if k >= upper else "unresolved"
            for k in gates
        },
    }


def analyze(signal, rows, gates, tol):
    check(signal.drift == 0)
    ext = {i: trace(signal, r.l, r.r, tol) for i, r in rows.items()}
    some = decision(rows, ext, gates)
    every = decision(rows, ext, gates, every=True)
    check(all(Q(a) <= Q(b) for a, b in zip(some["required"], every["required"], strict=True)))
    error = max(max(v.a - v.lo, v.hi - v.b) for v in ext.values())
    return {
        "some": some,
        "every": every,
        "affine": drifted(signal, rows, ext, gates, tol),
        "range_error": str(error),
    }


def curve(rows, extrema, sgn, inner):
    """Exact upper envelope of affine lower bounds on k for magnitude c>=0.

    For each pair i,j, k >= (y_i-y_j-e_i-e_j + c*(a_j-b_i))/(u_i+u_j).
    a,b are signed bounds on the minimum and maximum. Include the diagonal
    and k>=0. Sorted slopes let each new line remove at most a final run.
    """
    check(type(sgn) is int and sgn in (-1, 1))
    terms = []
    for key, r in rows.items():
        z = extrema[key].transform(sgn)
        a, b = (z.a, z.b) if inner else (z.lo, z.hi)
        terms.append((key, r.y - r.rounding, r.y + r.rounding, r.sigma, a, b))
    lines = {Q(0): (Q(0), [])}
    for i, l, _, u, _, b in terms:
        for j, _, h, v, a, _ in terms:
            slope = (a - b) / (u + v)
            base = (l - h) / (u + v)
            if slope not in lines or lines[slope][0] < base:
                lines[slope] = (base, [i, j])
    hull = []
    for slope, (base, pair) in sorted(lines.items()):
        while hull:
            t, d, e, _ = hull[-1]
            start = (d - base) / (slope - e)
            if start > t:
                break
            hull.pop()
        hull.append((start if hull else Q(0), base, slope, pair))
    check(hull[-1][2] >= 0)
    return hull


def response_range(rows, extrema, k, sgn, inner):
    """Invert the entire curve at the chosen gate, preserving its active pairs."""
    hull = curve(rows, extrema, sgn, inner)
    required, x = min((b + t * m, t) for t, b, m, _ in hull)
    out = {
        "segments": [[str(t), str(b), str(m), pair] for t, b, m, pair in hull],
        "best": {"required": str(required), "magnitude": str(x)},
    }
    lo, hi = Q(0), None
    left = right = None
    for _, b, m, pair in hull:
        if m > 0 and (hi is None or k - b < hi * m):
            hi, right = (k - b) / m, pair
        elif m < 0 and k - b < lo * m:
            lo, left = (k - b) / m, pair
        elif m == 0 and k < b:
            return out | {"empty": True, "conflict": pair}
    empty = hi is not None and hi < lo
    check(empty == (k < required))
    return out | {
        "empty": empty,
        "minimum": str(lo),
        "maximum": str(hi) if hi is not None else None,
        "low_pair": left,
        "high_pair": right,
    }


def invert(signal, rows, k, tol):
    check(k >= 0 and tol > 0)
    unit = replace(signal, response=Q(1), drift=Q(0))
    ext = {i: trace(unit, r.l, r.r, tol) for i, r in rows.items()}
    return {
        key: {
            t: response_range(rows, ext, k, s, inner)
            for t, inner in (("outer", False), ("inner", True))
        }
        for key, s in (("positive", 1), ("negative", -1))
    } | {"extrema": {k: v.record() for k, v in ext.items()}}


def adverse(rows, ranges, baseline):
    """Find a simultaneous lower certificate for nonnegative mixtures of all models."""
    proofs = []
    if baseline <= 0:
        return proofs
    lows = sorted(rows, key=lambda k: rows[k].y - rows[k].rounding - baseline * rows[k].sigma)
    start = rows[lows[-1]]
    level = start.y - start.rounding - baseline * start.sigma
    ls = [k for k, r in rows.items() if r.y - r.rounding - baseline * r.sigma == level]
    us = [k for k, r in rows.items() if r.y + r.rounding + baseline * r.sigma == level]
    check(ls and us)
    for i in ls:
        for j in us:
            sigma = rows[i].sigma + rows[j].sigma
            need = {name: (Q(ext[j][0]) - Q(ext[i][1])) / sigma for name, ext in ranges.items()}
            if all(v > 0 for v in need.values()):
                proofs.append(
                    {
                        "pair": [i, j],
                        "base": str(baseline),
                        "slopes": {n: str(v) for n, v in need.items()},
                    }
                )
    return proofs


@dataclass(frozen=True)
class Blend:
    waves: tuple
    weights: tuple
    drift: Q
    reference: Q

    @property
    def curvature(self):
        return sum(abs(x) * w.curvature for x, w in zip(self.weights, self.waves, strict=True))

    def point(self, t):
        lo = hi = self.drift * (t - self.reference)
        for x, w in zip(self.weights, self.waves, strict=True):
            if x:
                a = scale(w.point(t), x)
                lo += a.low
                hi += a.high
        return Band(lo, hi)


def profile(rows, waves, ranges, tol, affine):
    """Post hoc lower and upper bounds on the best nonnegative linear combination.

    The LP allows distinct times for its terms. To certify an upper value,
    evaluate the sum at common times and re-optimize only the intercept.
    """
    reference = next(iter(waves.values())).reference
    answers = []
    keys = list(rows)
    for s in (-1, 1) if affine else (0,):
        lines = []
        for key, r in rows.items():
            l, h = s * (r.l - reference), s * (r.r - reference)
            high = [Q(ranges[k][key][1]) for k in waves]
            low = [-Q(ranges[k][key][0]) for k in waves]
            lines.extend(
                [
                    ((1,), (max(l, h), *high), r.sigma, r.y - r.rounding),
                    ((-1,), (-min(l, h), *low), r.sigma, -r.y - r.rounding),
                ]
            )
        p = minimize(lines, 1)
        blend = Blend(tuple(waves.values()), p.weights[1:], s * p.weights[0], reference)
        bounds = {i: trace(blend, r.l, r.r, tol) for i, r in rows.items()}
        upper, point = minimum(faces(rows, bounds, False, True))
        check(p.scale <= upper)
        answers.append(
            {
                "lower": str(p.scale),
                "upper": str(upper),
                "sign": s,
                "weights": dict(zip(waves, map(str, blend.weights), strict=True)),
                "drift": str(blend.drift),
                "offset": str(point),
                "dual": [[keys[i // 2], i % 2, str(v)] for i, v in p.prices.items()],
            }
        )
    return {
        "required": [str(min(Q(v[k]) for v in answers)) for k in ("lower", "upper")],
        "branches": answers,
    }
