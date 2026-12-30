"""Explicit stability and sharp ambiguity at fixed volume, for the sup norm on directional jets."""

from fractions import Fraction as Q
from math import floor

from .casimir_shells import check, spectrum, upper
from .deform_bounds import coefficient
from .deform_search import basis, tail
from .levels_models import number
from .radiative import interval


def unit_root(q, n):
    """Enclose min(1,q^(1/n)) by dyadic bisection with a relative grid."""
    check(q > 0)
    if q >= 1:
        return Q(1), Q(1)
    scale = 1 << (80 + max(0, q.denominator.bit_length() - q.numerator.bit_length() + n) // n)
    a, b = 0, scale
    v = floor(q * scale**n)
    while a + 1 < b:
        m = (a + b) // 2
        if m**n <= v:
            a = m
        else:
            b = m
    return Q(a, scale), Q(b, scale)


def constants(n):
    """Bound every power sum discrepancy by cost[m] times the response discrepancy."""
    mass = spectrum(n, 192)[0].lo
    cost = [Q(0), Q(0)]  # p_1 is exactly zero
    records = []
    for m in range(2, n + 1):
        slope = interval(coefficient(n, m)["response"]).absolute()
        direct = extra = Q(0)
        if m >= 4:
            for parts, c in basis(n, 192, m):
                if len(parts) == 1 or min(parts) < 2:
                    continue
                ampl = n ** (len(parts) - 1) * sum(cost[j] for j in parts)
                direct += c.absolute().hi * ampl
            # Total l1 mass of the unknown tail in the power-sum basis:
            # at most 2^(m-1) times a single monomial Cauchy bound.
            h = m // 2
            extra = 2 ** (m - 1) * tail(n, 192, m) * h * n ** (h - 1) * max(cost[: m - 1])
        price = upper((1 + (direct + extra) / mass) / slope.lo)
        cost.append(price)
        records.append(
            {
                "m": m,
                "diagonal": slope.record(),
                "finite": str(direct),
                "tail": str(extra),
                "cost": str(price),
            }
        )
    return mass, records, max(cost)


def precision(n, d, epsilon):
    check(type(n) is type(d) is int and 2 <= n <= 10 and 1 <= d <= 128)
    eps = number(epsilon)
    check(0 < eps <= 1)
    mass, records, price = constants(n)
    factor = 1 if d == 1 else 2 * d * n * n
    # Sort the projected scalars. Integrating a separating polynomial between
    # corresponding entries gives gap^n <= 2*8^(n-1)*max moment discrepancy.
    raw = eps * 2 * 8 ** (n - 1) * price
    _, hi = unit_root(raw / (Q(2, factor) ** n), n)
    top = 2 * hi
    # Opposite offsets of one regular n-gon. All lower orders coincide.
    # At h<=1 the only mismatch has absolute size price_n*n*2^(2-n)*h^n.
    c = Q(records[-1]["diagonal"][1]) * Q(n, 2 ** (n - 2))
    h, _ = unit_root(eps / c, n)
    lower = 2 * h / n**2
    check(0 < lower <= top <= 2 and c * h**n <= eps and (top == 2 or top**n >= factor**n * raw))
    return {
        "status": "bounded" if top < 2 else "trivial",
        "mass_floor": str(mass),
        "orders": records,
        "price": str(price),
        "factor": factor,
        "power": str(raw),
        "cost": str(c),
        "example_scale": str(h),
        "lower": str(lower),
        "upper": str(top),
    }
