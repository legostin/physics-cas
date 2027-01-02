"""Exact interpolation budgets and a missing polynomial in factored form."""

from fractions import Fraction as Q

from .copy_algebra import check
from .rescale import rat


def plan(points, degree):
    """Merge redundant derivative prefixes and supply a distinguishing probe."""
    check(type(degree) is int and degree > 0, "Нужны положительные границы степени")
    orders = {}
    for x, order in points:
        check(type(order) is int and order >= 0, "Порядок производной должен быть целым и ≥ 0")
        key = rat(x)
        orders[key] = max(orders.get(key, 0), order)
    check(orders, "Для каждой волны укажите хотя бы одну точку")
    sites = [[str(x), j] for x, j in sorted(orders.items())]
    count = sum(j + 1 for _, j in sites)
    need = max(0, degree + 1 - count)
    result = {"sites": sites, "degree": degree, "capacity": count, "missing": need}
    if not need:
        return result | {"blind_term": None, "additional": None}
    probe = Q(0)
    while probe in orders:
        probe += 1
    # The correcting polynomial is the product of the listed powers, divided
    # by its value at this new point. This avoids huge powers for large orders.
    return result | {
        "blind_term": {
            "factors": [[x, j + 1] for x, j in sites],
            "normalize_at": str(probe),
            "degree": count,
        },
        "additional": {"site": str(probe), "order": need - 1},
    }


def value(term, point):
    """Evaluate a normalized product using exact rational arithmetic."""
    point = Q(point)
    probe = Q(term["normalize_at"])
    v = Q(1)
    for x, multiplicity in term["factors"]:
        x = Q(x)
        v *= ((point - x) / (probe - x)) ** multiplicity
    return v
