"""Constant-volume log-radius profiles for canonical two-angle kinematics."""

from fractions import Fraction as Q
from functools import lru_cache

from .shield_fourier import Group
from .torus_masks import check
from .vacuum import first

LOW = ((1, 0), (0, 1), (2, 0), (0, 2), (1, 1), (1, -1))


def verify_group(g):
    check(
        not any(g.survives(k) for k in LOW),
        "Нужны два разных ортогональных гармонических направления",
    )


def deficit(n, x):
    # x = lambda^2. Target x I in U,V, hence 2 I in chi_1,chi_2.
    return x - n * x * x / 8


def power(g, r, t):
    """An explicit nonconstant term in the surviving sum of kth powers."""
    d = first(g)
    for i in range(d, -1, -1):
        for j in (d - i, i - d):
            if g.survives((i, j)):
                return {"order": d, "indices": [i, j], "harmonic": [r * i, t * j]}
    raise ValueError("Не найден гармонический свидетель")


@lru_cache(maxsize=128)
def find(g, extra, winding):
    # Use a cyclic orbit with independent characters 1,h. Sector shifts
    # must act by a common permutation on these extra radii too.
    tried = 0
    for p in range(5, extra + 1):
        choices = []
        for r in range(1, winding + 1):
            if not g.survives((p * r, 0)):
                continue
            for h in range(2, p - 1):
                if 2 * h == p:
                    continue
                for t in range(1, winding + 1):
                    tried += 1
                    if g.survives((h * r, -t)):
                        choices.append((max(r, t), r + t, r, t, h))
        if choices:
            _, _, r, t, h = min(choices)
            return (p, r, t, h), len(choices), tried
    return None, 0, tried


def kinetic(group, x, extra, winding):
    n = group.order
    verify_group(group)
    left = deficit(n, x)
    data = {
        "target": str(x),
        "active": str(n * x * x / 8),
        "deficit": str(left),
        "active_power": power(group, 1, 1),
    }
    if left < 0:
        return data | {"status": "excess"}
    if not left:
        return data | {"status": "filled", "minimum": n, "total": n}
    data["minimum"] = n + 5
    if extra < 5:
        return data | {"status": "dimension"}
    candidate, num, tried = find(group, extra, winding)
    data.update(options=num, tested=tried)
    if candidate is None:
        return data | {"status": "unresolved"}
    p, r, t, h = candidate
    g = Group(p, 1, h)
    verify_group(g)
    shifts = []
    for a, b in group.nodes():
        i = (a * r * p) % p
        check(i.denominator == 1 and (b * t - Q(h * i, p)) % 1 == 0)
        shifts.append(int(i))
    leak = power(g, r, t)
    check(group.survives(leak["harmonic"]))
    return data | {
        "status": "filled",
        "total": n + p,
        "extra": {
            "size": p,
            "slope": h,
            "wind": [r, t],
            "shifts": shifts,
            "squares": [str(2 * left / (p * q * q)) for q in (r, t)],
            "power": leak,
        },
    }
