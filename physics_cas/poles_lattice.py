"""Guaranteed KK channel and pole counts in a possibly anisotropic box."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor

from . import poles_exact
from .casimir_shells import check, lower, upper
from .evolve_model import root
from .mixing_cover import TAU_HI, TAU_LO
from .vacuum_series import Box


@dataclass(frozen=True)
class Geometry:
    n: int
    wrapped: int
    mass: Box
    delta: Q
    gravity: Q

    def limits(self):
        check(0 <= self.wrapped <= self.n and 1 <= self.n <= 40)
        check(1 <= self.mass.lo <= self.mass.hi <= 10**18 and 0 <= self.delta <= Q(1, 10))
        check(Q("1e-21") <= self.gravity <= Q("1e-1"))
        # exp(-d) >= 1-d. Apply to log-radius fluctuations of either sign.
        a = lower(self.mass.lo * (1 - self.delta), 10**6)
        b = upper(self.mass.hi / (1 - self.delta), 10**6)
        return Grid(self.n, self.wrapped, a, b)


@dataclass(frozen=True)
class Grid:
    n: int
    d: int
    lo: Q
    hi: Q
    cut: int | None = None

    @property
    def p(self):
        return self.n - self.d


def constants(G):
    h = Q("6.62607015e-34")
    e = Q("1.602176634e-19")
    c = 299792458
    K = h * c**5 / (4 * G * e**2)
    L = h * c * 10**15 / e
    return (
        Box(Q(floor(K / TAU_HI**2)), Q(ceil(K / TAU_LO**2))),
        Box(lower(L / TAU_HI), upper(L / TAU_LO)),
    )


@lru_cache(maxsize=64)
def volumes(n):
    """Bounds on the unit ball from V_k = 2*pi*V_(k-2)/k."""
    check(type(n) is int and 0 <= n <= 40)
    if n <= 1:
        return Box(Q(1 + n), Q(1 + n))
    t = volumes(n - 2)
    return Box(lower(t.lo * TAU_LO / n, 10**42), upper(t.hi * TAU_HI / n, 10**42))


@lru_cache(maxsize=64)
def half_diagonal(n):
    return upper(root(Q(n)).hi / 2, 10**10)


def ball(n, r, down):
    """One bound for either the closed or the open Euclidean ball.

    Return the inner or outer comparison volume before integer rounding.
    The boundary has measure zero. Each nearest-point cube has volume one.
    """
    check(n > 0 and r >= 0)
    if down:
        return volumes(n).lo * max(Q(0), r - half_diagonal(n)) ** n
    return volumes(n).hi * (r + half_diagonal(n)) ** n


def annulus(p, a, b):
    """Even lower bound on the number of signed vectors with a < |k| < b."""
    if not p or b <= a:
        return 0
    diff = ball(p, b, True) - ball(p, a, False)
    return 2 * max(0, ceil(diff / 2))


def outside(p, a, b):
    """Even upper bound on the number with positive norm in [a,b]."""
    if not p or b < a:
        return 0
    return 2 * max(0, floor((ball(p, b, False) - ball(p, a, True)) / 2))


def channels(d, r):
    # Zero and one real cosine per nonzero pair (+q,-q). Count the zero
    # separately even when the lower comparison ball is empty.
    if not d or not r:
        return 1
    t = ceil(ball(d, r, True))
    return t // 2 + 1


def ceiling(grid, n, r):
    """Upper count including the origin and both signs."""
    if not n or not r:
        return 1
    if grid.cut is not None:
        return poles_exact.ball(n, grid.cut, r, closed=True)
    return floor(ball(n, r, False))


@lru_cache(maxsize=4096)
def poles(grid, E, eta):
    check(E > 0 and 0 < eta < 1)
    a = eta * E / grid.lo
    b = E / grid.hi
    if grid.cut is None:
        return annulus(grid.p, a, b)
    return poles_exact.shell(grid.p, grid.cut, a, b, closed=False)


@lru_cache(maxsize=8192)
def vectors(grid, E, eta, alpha):
    check(E > 0 and 0 < eta < 1 and 0 <= alpha < Q(1, 2))
    c = alpha * eta * E / grid.hi
    if grid.cut is None:
        return channels(grid.d, c)
    return poles_exact.pairs(grid.d, grid.cut, c)


def counts(grid, E, eta, alpha):
    return vectors(grid, E, eta, alpha), poles(grid, E, eta)


def shell(grid, E, eta, alpha):
    a = eta * E / grid.lo
    b = E / grid.hi
    z = eta * E / grid.hi
    w = E / grid.lo
    c = alpha * eta * b
    n, k = counts(grid, E, eta, alpha)
    total = (
        outside(grid.p, z, w)
        if grid.cut is None
        else poles_exact.shell(grid.p, grid.cut, z, w, closed=True)
    )
    check(0 <= k <= total)
    return {
        "inner": [str(a), str(b)],
        "outer": [str(z), str(w)],
        "gauge_radius": str(c),
        "channels": n,
        "poles": k,
        "pole_ceiling": total,
    }
