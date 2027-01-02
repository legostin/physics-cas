"""Darboux enclosures for the two optical edges using directed integer rounding.

All entries have a common fixed-point denominator inside the sums. Translate
only the final endpoints to exact fractions. This computation and its bridge
to the moment test must be distinguished from the unconditional Lean bound.
"""

from fractions import Fraction as Q
from functools import lru_cache

D = 10**15
MASS = 3 * D // 4


def up(x, y):
    return -((-x) // y)


def step(i, n):
    """Bounds for S(4i/n) on the first half-rise, 0 ≤ i ≤ n/8."""
    if i == 0:
        return 0, 0
    # S = 1/(1+exp(x)), x = (1−2t)/(t(1−t)), 0<t≤1/2.
    p, q = n * (n - 8 * i), 4 * i * (n - 4 * i)
    if p >= 64 * q:
        return 0, 1  # exp(64)>2^64>D
    # At x/64 ≤ 1, the tail in Horner form after order 16 is
    # bounded by one unit of the term at order 16.
    top = 2 * D
    bot = D
    for k in range(16, 0, -1):
        den = 64 * k * q
        bot = D + (p * bot) // den
        top = D + up(p * top, den)
    for _ in range(6):
        bot = bot**2 // D
        top = up(top**2, D)
    return D**2 // (D + top), up(D**2, D + bot)


def plateau(n):
    left = [step(i, n) for i in range(n // 8 + 1)]
    left += [(D - u, D - l) for l, u in reversed(left[:-1])]
    return left + [(D, D)] * (n // 2 - 1) + left[::-1]


def envelope(table):
    """Integrate (x−t)h(t) on whole cells enclosing h by its endpoint range."""
    n = len(table) - 1
    l = r = a = b = 0
    y = [(0, 0)] * (n // 4 + 1)
    for i in range(n):
        c = min(table[i][0], table[i + 1][0])
        d = max(table[i][1], table[i + 1][1])
        l += 2 * a + c
        r += 2 * b + d
        a += c
        b += d
        if (i + 1) % 4 == 0:
            y.append((l // (2 * n * n), up(r, 2 * n * n)))
    # Symmetry and exact area fix the middle value.
    y[-1] = (MASS // 2, MASS // 2)
    return y + [(MASS - u, MASS - v) for v, u in reversed(y[:-1])]


def maximum(num, den, h, g):
    """On [1/2,3/4] the obstacle is ε²G + 16h(4t−2), outside it is ≤ 3/4."""
    n = len(h) - 1
    lower = upper = 0
    for i in range(n // 2, 3 * n // 4):
        j = 4 * i - 2 * n
        lower = max(lower, num * g[i][0] // den + 16 * h[j][0])
        upper = max(upper, up(num * g[i + 1][1], den) + 16 * max(h[j][1], h[j + 4][1]))
    return lower, upper


def kernel(z, upper):
    # (cosh(√z)−1)/z, including the limit 1/2 at z=0. The normalized
    # positive tail after z^7/16! is at most its last included term.
    a = D if upper else 0
    for k in range(8, 0, -1):
        v = D * D + z * a
        w = D * (2 * k) * (2 * k - 1)
        a = up(v, w) if upper else v // w
    return a


def vacuum(num, den, h):
    n = len(h) - 1
    l = u = 0
    for i in range(n // 2):
        # The two nonnegative factors are bounded separately on each cell.
        x = (n // 2 - i - 1) * h[i][0] // n
        y = up((n // 2 - i) * h[i + 1][1], n)
        low = 4 * num * x * x // (D * den)
        high = up(4 * num * y * y, D * den)
        l += 4 * x * x * kernel(low, False) // (D * D)
        u += up(4 * y * y * kernel(high, True), D * D)
    return Q(2 * l, D * n), Q(2 * u, D * n)


def intensity(num, den, g, peak):
    # Normalized (1/(1−ε²G/M)^2−1)/ε² increases with G/M.
    def cost(x, m, upper):
        p = D * x * den * (2 * m * den - num * x)
        q = (m * den - num * x) ** 2
        return up(p, q) if upper else p // q

    n = len(g) - 1
    l = sum(cost(g[i][0], peak[1], False) for i in range(n))
    u = sum(cost(g[i + 1][1], peak[0], True) for i in range(n))
    return (
        (Q(l, D * n), Q(u, D * n)),
        (Q(cost(MASS, peak[1], False), D), Q(cost(MASS, peak[0], True), D)),
    )


@lru_cache(maxsize=32)
def enclose(e, bits):
    if type(bits) is not int or not 6 <= bits <= 18 or not 0 < e <= 1:
        raise ValueError("Нужны 6–18 двоичных делений и 0<ε≤1")
    v = Q(e) ** 2
    a, b = v.numerator, v.denominator
    h = plateau(2**bits)
    g = envelope(h)
    m = maximum(a, b, h, g)
    p = vacuum(a, b, h)
    q, r = intensity(a, b, g, m)
    return (Q(m[0], D), Q(m[1], D)), (p, q, r)
