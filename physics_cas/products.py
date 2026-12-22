"""Sharp monomial bounds over positive reals. No floating-point logarithms."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache, total_ordering
from math import gcd, lcm

import sympy as sp

from . import cone
from .contrast import Limit, dot
from .drive_models import check


def power(q, n):
    if q == 1:
        return Q(1)
    if abs(n) * max(q.numerator.bit_length(), q.denominator.bit_length()) > 120000:
        raise Limit("Слишком велико точное произведение")
    return q**n


@lru_cache(maxsize=1024)
def log_bounds(q):
    """Rigorous sign filter for large products. For 1 ≤ y ≤ 2,
    u=(y-1)/(y+1) ≤ 1/3. In 2 atanh(u) after 12 terms the tail
    is at most 2/(3^25 (1-1/9)). Never use this for equality.
    """
    if q < 1:
        a, b = log_bounds(1 / q)
        return -b, -a
    k = q.numerator.bit_length() - q.denominator.bit_length()
    k -= int(q < 2**k)

    def small(y):
        u = (y - 1) / (y + 1)
        v = u
        result = Q(0)
        for j in range(1, 25, 2):
            result += 2 * v / j
            v *= u * u
        return int(result * 10**11)

    lo = small(q / 2**k) + k * small(Q(2))
    return lo, lo + 2 * (k + 1)


@total_ordering
class Log:
    """A rational linear combination of logarithms. Zero denotes log(1).

    Merge coefficients before taking powers. Keeping a single radical at
    each pivot would repeatedly multiply root degrees even when they cancel.
    """

    __slots__ = ("terms",)
    __hash__ = None

    def __init__(self, base, degree=1):
        check(isinstance(base, (Q, int)) and base > 0 and type(degree) is int and degree > 0)
        self.terms = {Q(base): Q(1, degree)} if base != 1 else {}

    def radical(self):
        d = lcm(*(w.denominator for w in self.terms.values()))
        q = Q(1)
        for v, w in self.terms.items():
            q *= power(v, int(w * d))
        return q, d

    def sign(self):
        if not self.terms:
            return 0
        if any(v.denominator > 64 or abs(v) > 64 for v in self.terms.values()):
            low = high = Q(0)
            for x, v in self.terms.items():
                a, b = log_bounds(x)
                low += v * (a if v > 0 else b)
                high += v * (b if v > 0 else a)
            if low > 0 or high < 0:
                return 1 if low > 0 else -1
        q = self.radical()[0]
        return (q > 1) - (q < 1)

    def __bool__(self):
        return self.sign() != 0

    def __neg__(self):
        return self * -1

    def __add__(self, other):
        if not isinstance(other, Log):
            return self if other == 0 else NotImplemented
        z = Log(1)
        z.terms = self.terms.copy()
        for q, w in other.terms.items():
            v = z.terms.get(q, 0) + w
            if v:
                z.terms[q] = v
            else:
                z.terms.pop(q, None)
        return z

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, c):
        z = Log(1)
        if c:
            z.terms = {q: v * c for q, v in self.terms.items()}
        return z

    __rmul__ = __mul__

    def __truediv__(self, c):
        return self * (Q(1) / c)

    def __eq__(self, other):
        if isinstance(other, Log):
            return not (self - other)
        return other == 0 and not self

    def __lt__(self, other):
        return (self - other).sign() < 0

    def show(self):
        """Remove perfect powers for a compact exact [radicand, root degree]."""
        q, d = self.radical()
        if q == 1:
            return ["1", 1]
        if d > 10000 or max(q.numerator.bit_length(), q.denominator.bit_length()) > 13000:
            raise Limit("Слишком велико точное представление корня")
        for p in sp.factorint(d):
            while d % p == 0:
                a, x = sp.integer_nthroot(q.numerator, p)
                b, y = sp.integer_nthroot(q.denominator, p)
                if not x or not y:
                    break
                q, d = Q(a, b), d // p
        return [str(q), d]

    @classmethod
    def parse(cls, item):
        return cls(Q(item[0]), item[1])


def log(x):
    if isinstance(x, Log):
        return x
    check(x == 0)
    return Log(1)


@dataclass(frozen=True)
class Band:
    name: str
    row: tuple
    lo: Q
    hi: Q

    def __post_init__(self):
        check(all(isinstance(x, (int, Q)) for x in (*self.row, self.lo, self.hi)))
        check(0 < self.lo <= self.hi and self.row)
        object.__setattr__(self, "row", tuple(map(Q, self.row)))
        object.__setattr__(self, "lo", Q(self.lo))
        object.__setattr__(self, "hi", Q(self.hi))


def optimize(rows, goal):
    """A and -A constrain each variable in log coordinates, with free signs."""
    b = tuple(u for r in rows for u in (Log(r.hi), -Log(r.lo)))
    cols = [tuple(v for r in rows for v in (r.row[j], -r.row[j])) for j in range(len(goal))]
    cols += [tuple(-v for v in col) for col in cols]
    sol = cone.solve(cols, b, (*goal, *(-v for v in goal)))
    prices = tuple(a - b for a, b in zip(sol.prices[::2], sol.prices[1::2], strict=True))
    check(
        all(
            dot(prices, col) == (v if sol.feasible else 0)
            for col, v in zip(zip(*(r.row for r in rows), strict=True), goal, strict=True)
        )
    )
    edge = log(
        sum(
            (v * Log(r.hi if v > 0 else r.lo) for v, r in zip(prices, rows, strict=True) if v), Q(0)
        )
    )
    weights = {r.name: str(w) for r, w in zip(rows, prices, strict=True) if w}
    if not sol.feasible:
        check(edge < 0)
        return {"conflict": weights, "product": edge.show()}
    point = [log(a - b) for a, b in zip(sol.x[: len(goal)], sol.x[len(goal) :], strict=True)]
    check(all(Log(r.lo) <= dot(r.row, point) <= Log(r.hi) for r in rows))
    check(edge == dot(goal, point))
    return {"point": [v.show() for v in point], "bound": edge.show(), "weights": weights}


@lru_cache(maxsize=128)
def dependencies(matrix):
    return tuple(tuple(primitive(w)) for w in sp.Matrix(matrix).T.nullspace())


def fit(rows):
    check(rows and len({r.name for r in rows}) == len(rows))
    # Often the same exponent matrix is tested on many sign branches.
    # A single violated identity is enough. If none rejects, solve jointly.
    for w in dependencies(tuple(r.row for r in rows)):
        for sign in (1, -1):
            weights = {r.name: sign * c for r, c in zip(rows, w, strict=True) if c}
            q = Q(1)
            for r in rows:
                if k := weights.get(r.name):
                    q *= power(r.hi if k > 0 else r.lo, k)
            if q < 1:
                return {
                    "conflict": {key: str(x) for key, x in weights.items()},
                    "product": Log(q).show(),
                }
    return optimize(rows, (Q(0),) * len(rows[0].row))


def primitive(values):
    n = lcm(*(Q(v).denominator for v in values))
    numbers = [int(n * Q(v)) for v in values]
    g = gcd(*numbers)
    return [v // g for v in numbers]


def relations(rows):
    """A basis of multiplicative identities among the observation channels."""
    kernel = dependencies(tuple(r.row for r in rows))
    return [{r.name: v for r, v in zip(rows, w, strict=True) if v} for w in kernel]


def project(rows, goal):
    """Both bounds include attainers. A null direction covers all positive values."""
    for ray in sp.Matrix([r.row for r in rows]).nullspace():
        vector = tuple(map(Q, ray))
        if scale := dot(goal, vector):
            return {"ray": [str(x / scale) for x in vector], "range": None}
    low = optimize(rows, tuple(-x for x in goal))
    high = optimize(rows, goal)
    return {
        "lower": low,
        "upper": high,
        "range": [(-Log.parse(low["bound"])).show(), high["bound"]],
    }
