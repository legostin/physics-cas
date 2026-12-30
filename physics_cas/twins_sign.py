"""Sign of a periodic Casimir energy difference divided by t^m sin(m ψ)."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, prod

from .casimir_shells import check, constant, prefactor, relative, spectrum, upper
from .evolve_model import exp_box, root
from .vacuum_series import Box


def partitions(k, minimum=1):
    if k == 0:
        yield ()
    for j in range(minimum, k + 1):
        for t in partitions(k - j, j):
            yield (j, *t)


def odd_factor(m, j):
    """Twice the coefficient of sin(m ψ) in a sum of jth powers."""
    check(m % 2 == 1 and 3 <= m <= j < 2 * m and j % 2 == 1)
    return Q((-1) ** ((m - 1) // 2) * m * comb(j, (j - m) // 2), 2 ** (j - 2))


@lru_cache(maxsize=96)
def layers(n, m, depth, cut):
    """At degree < 2m only one odd power from the differing ring is possible."""
    out = []
    for k in range(m, m + depth + 1):
        for j in range(m, k + 1, 2):
            for p in partitions(k - j):
                den = prod(factorial(a) for a in Counter(p).values())
                weight = prod(n - m if i % 2 else n for i in p)
                raw = constant(n, cut, (*p, j))
                term = raw.scale(odd_factor(m, j) * weight / den)
                out.append((k, (*p, j), raw, term))
    return tuple(out)


@lru_cache(maxsize=512)
def absolute(n, r):
    e = upper(exp_box(2 * r).hi)
    a = 1 / (2 - e)
    b = a ** ((n + 4) // 2)
    if n % 2:
        b *= root(a).hi
    return e, upper(b)


def remainder(n, m, j, delta, mass, extreme):
    """One bound for a whole tail after division, including at angular zeros.

    In the l1 norm, removing sin(m ψ) costs at most k/m at degree k.
    Removing t^m leaves k-m degrees; the directional derivative is bounded
    by 2(k-m) times the bound for its value at unit relative speeds.
    """
    choices = []
    for i in range(2, 31):
        r = Q(i, 100)
        if r < 4 * delta:
            continue
        e, b = absolute(n, r)
        # At degree k the Fourier l1 mass at |h|≥m is at most
        # 2*z^(-m)*((z+1/z)/2)^k times the absolute majorant.
        # z=1 uses the unweighted estimate, without the factor two.
        for z in (
            (1, 2, 3, 4, 5, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 56, 64) if extreme else (1,)
        ):
            c = Q(z * z + 1, 2 * z)
            if 4 * delta * c > r:
                continue
            w = Q(2, z**m) if z > 1 else Q(1)
            v = upper(Q(2 * j, m) * mass * b * delta ** (j - m) * w * c**j / r**j)
            choices.append((v, r, e, b, z, c, w))
    v, r, e, b, z, c, w = min(choices)
    return {
        "start": j,
        "mass": str(mass),
        "tilt": z,
        "growth": str(c),
        "filter": str(w),
        "radius": str(r),
        "exp": str(e),
        "majorant": str(b),
        "value": str(v),
    }


def quotient(n, m, delta, cut, depth, *, extreme=True):
    check(type(n) is int and type(m) is int and type(cut) is int and type(depth) is int)
    check(3 <= m <= 15 and m % 2 and m <= n <= 32 and n <= cut <= 192)
    check(type(extreme) is bool)
    check(0 <= depth < min(m, 7) and 0 < delta <= Q(1, 20))
    finite, tails = spectrum(n, cut)
    rest = remainder(n, m, m + depth + 1, delta, finite.hi, extreme)
    distant = remainder(n, m, m, delta, tails, extreme)
    # Degree m becomes constant upon division. Start at m+1 for its derivative.
    varying = remainder(n, m, m + 1, delta, tails, extreme)
    error = Q(rest["value"]) + Q(distant["value"])
    rate = 2 * ((depth + 1) * Q(rest["value"]) + Q(varying["value"]))
    small = []
    base = None
    for k, p, raw, term in layers(n, m, depth, cut):
        if k == m:
            base = term
        else:
            x = upper(term.absolute().hi * delta ** (k - m))
            error += x
            rate += (k - m) * x
        small.append({"degree": k, "parts": list(p), "raw": raw.record(), "term": term.record()})
    scale = prefactor(n)
    out = relative((base + Box(-error, error)) * scale.scale(-1))
    return {
        "n": n,
        "m": m,
        "delta": str(delta),
        "cut": cut,
        "depth": depth,
        "layers": small,
        "near": rest,
        "far": distant,
        "extreme": extreme,
        "varying": varying,
        "base": base.record(),
        "error": str(error),
        "rate": str(rate),
        "prefactor": scale.record(),
        "value": out.record(),
        "slope": str(upper(scale.hi * rate)),
        "sign": 1 if out.lo > 0 else -1 if out.hi < 0 else 0,
    }
