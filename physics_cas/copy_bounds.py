"""Monotone rational enclosures for intensity and the nearest single copy."""

from fractions import Fraction as Q

from .copy_algebra import check
from .rescale import rat


def digits(data):
    bits = data.get("bits", 48)
    check(type(bits) is int and 1 <= bits <= 128, "Ожидается от 1 до 128 шагов деления")
    return bits


def bracket(probe, bits):
    """Bracket a strictly increasing zero on [0, 1], retaining exact endpoint hits."""
    l, u = Q(0), Q(1)
    if probe(l) == 0:
        return l, l
    if probe(u) == 0:
        return u, u
    check(probe(l) < 0 < probe(u))
    for _ in range(bits):
        m = (l + u) / 2
        v = probe(m)
        if v == 0:
            return m, m
        if v < 0:
            l = m
        else:
            u = m
    return l, u


def field(data):
    check(set(data) >= {"mode", "error"} and set(data) <= {"mode", "error", "scale", "bits"})
    eps = rat(data["error"])
    s = rat(data.get("scale", 1))
    check(0 <= eps <= 1 and s > 0, "Требуются 0 ≤ error ≤ 1 и scale > 0")
    l, u = bracket(lambda r: eps**2 - (1 + r**2) * (1 - r**2) ** 2, digits(data))
    return {
        "status": "zero_floor" if eps == 1 else ("positive_floor" if l else "lower_unresolved"),
        "scale": str(s),
        "target_magnitude": str(s * s),
        "parameter": [str(l), str(u)],
        "intensity": [str(s * r * (1 + r**2) / 4) for r in (l, u)],
    }


def shape(a, x):
    return 9 * a * x * (x * x + 6 * x + 1) / (1 + 3 * x) ** 2


def slope(a, b, x):
    return 4 * b * x * (1 + 3 * x) ** 2 - 9 * a * (1 - x * x) ** 2


def contact(a, b, e, l, u):
    """If a rational threshold touches the nonlinear branch, try a common root.

    A candidate must pass both original equations exactly. A failed attempt
    leaves an enclosing interval, never a rounded decision.
    """
    from sympy import Poly, symbols

    x = symbols("x")
    p = Poly(slope(a, b, x), x, domain="QQ")
    q = Poly(9 * a * x * (x * x + 6 * x + 1) - e * (1 + 3 * x) ** 2, x, domain="QQ")
    joint = p.gcd(q)
    for root in joint.ground_roots():
        value = Q(str(root))
        if l <= value <= u and not slope(a, b, value) and shape(a, value) == e:
            return value, value
    return l, u


def experiment(data, a, b):
    norm = 6 * a + 4 * b
    check(not ("error" in data and "absolute_sq" in data), "Укажите error либо absolute_sq")
    bits = digits(data)
    if "error" in data:
        eps = rat(data["error"])
        check(eps >= 0 and norm > 0, "Для относительной ошибки нужны ненулевой сигнал и error ≥ 0")
        budget = eps**2 * norm
    elif "absolute_sq" in data:
        budget = rat(data["absolute_sq"])
        check(budget >= 0, "Квадрат абсолютной ошибки не может быть отрицательным")
    else:
        budget = None
    gap = 27 * a * (a - b) ** 2 - 8 * b**3
    out = {"squared_amplitudes": [str(a), str(b)], "norm_sq": str(norm), "gap": str(gap)}
    if not a or not b:
        method = "perfect"
        low = high = Q(0)
    elif gap >= 0:
        method = "axial"
        low = high = 4 * b
    else:
        method = "transverse"
        l, u = bracket(lambda x: slope(a, b, x), bits)
        if budget is not None and shape(a, l) <= budget <= shape(a, u) and l != u:
            l, u = contact(a, b, budget, l, u)
        low, high = (min(4 * b, shape(a, x)) for x in (l, u))
        out["squared_tilt"] = [str(l), str(u)]
    status = "bounded"
    if budget is not None:
        out["budget_sq"] = str(budget)
        status = "excluded" if budget < low else ("compatible" if high <= budget else "undecided")
    return out | {"status": status, "branch": method, "distance_sq": [str(low), str(high)]}
