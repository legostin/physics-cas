"""Independent controls for the physical reduction and ratio search."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt

import sympy as sp

from physics_cas.ceiling import check
from physics_cas.ratio import cut
from physics_cas.ratio_problem import parse


def grid(r, quadratic):
    counts = Counter()
    for a, b in product(range(1, 21), repeat=2):
        p = parse(r["input"] | {"prices": [a, b]})
        # For xy>E², AM-GM gives 2√(ab), approached along ax=by.
        # For x>E and y>E use x=y tending to E from above.
        i = isqrt(400 * a * b) if quadratic else 10 * (a + b)
        for k, target in ((i, "proved"), (i + 1, "witness")):
            c = cut(p, Q(k, 10))
            check(c["status"] == target)
            if target == "witness":
                x, y, e = map(Q, c["at"])
                check(e > 0 and a * x + b * y <= Q(k, 10) * e)
                check(x * y > e * e if quadratic else min(x, y) > e)
            counts[target] += 1
    return dict(counts)


def variation():
    m, b, t, k = sp.symbols("m b t k")
    f, d, r = (
        (1 - t) / (1 + t),
        (1 - k * k * t) / (1 + k * k * t),
        4 * k * t / ((1 + t) * (1 + k * k * t)),
    )
    loss = m**2 + b**2 - (f * m + r * b) ** 2 - (d * b) ** 2
    check(
        sp.cancel(
            loss
            - 4
            * t
            * ((1 + k * k * t) * m - k * (1 - t) * b) ** 2
            / ((1 + t) * (1 + k * k * t)) ** 2
        )
        == 0
    )

    a, l, w, x, y, u, v, T, H, D = sp.symbols("a l w x y u v T H D")

    def energy(A, L, W, U, V, B):
        return (
            (
                (A - L) ** 2
                + L**2 * (W**2 + x**2 + y**2)
                + (U - L * W * x) ** 2
                + (V + L * W * y) ** 2
                + B**2
            )
            / 4
            + H
            - D
        )

    E = energy(a, l, w, u, v, T)
    # The new trial uses a fixed Casimir numerator. Divide by its changed volume.
    trial = energy(a * f, l / f, (f * w + r) / d, u / d, v / d, T / f) / (f * d)
    p, q = u - l * w * x, v + l * w * y
    X, Y = l**2 * (x**2 + y**2) / 4, (p**2 + q**2) / 4
    A, g = a * (l - a) / 4, (a - l) ** 2 / 4
    S = l * (l * w - x * p + y * q) / 4
    I = g + 2 * A + T**2 / 4 + E / 2 + X + Y
    J = l**2 * w**2 / 4 + X + Y + E / 2
    P = I - Y + 2 * k * S + k**2 * (J - X)
    check(sp.expand(trial.subs(t, 0) - E) == 0 and sp.expand(trial.diff(t).subs(t, 0) - 4 * P) == 0)
    check(
        sp.expand(
            I
            + 2 * k * l**2 * w / 4
            + k**2 * J
            - P
            - ((p + k * l * x) ** 2 + (q - k * l * y) ** 2) / 4
        )
        == 0
    )
    # Undo holding T fixed when varying x and y.
    full = E.subs(T, T - l * x * y)
    for c, term in (
        (x, l * x - w * p - (T - l * x * y) * y),
        (y, l * y + w * q - (T - l * x * y) * x),
    ):
        check(sp.expand(full.diff(c) - l * term / 2) == 0)
    return True


def forms(r):
    p = parse(r["input"])
    h, w, z, e, t = sp.symbols("h P z E t")
    ax = h, w, z, e
    c = z + 21 * e
    a = h + w + c + e / 2
    total = h + 2 * w
    gap = c + 7 * e - h
    cap = (
        a * a
        + (2 * a + c + e / 2 + total) * (gap + total + e / 2)
        - (2 * (h + w) + c + 2 * e) * gap
    )
    k = total + 4 * c - 6 * e
    j = 4 * z - h + w
    path = r["lower"]["path"]
    at = dict(
        zip(ax, [v * (1 + t) for v in path["vertex"]] + [sp.Rational(path["energy"])], strict=True)
    )
    for f, lost in zip(p.forms, (0, total**2 - 6 * gap * total), strict=True):
        raw = sp.Poly.from_dict(f, *ax, domain=sp.QQ).as_expr()
        check(sp.expand(raw - gap * k**2 + (cap - lost) * j) == 0)
        check(sp.expand(raw.subs(at) + 3 * t * (112 * t + 229) ** 2 / 196) == 0)
    check(sp.expand(gap.subs(at) + 3 * t) == 0 and sp.expand(j.subs(at)) == 0)
    check(sp.expand((48 + (total + 2 * z) / e).subs(at) - 104 - 56 * t) == 0)
    return {
        "ratio": "104 + 56 t",
        "both_forms": "-3 t (112 t + 229)^2 / 196",
        "Z": "-3 t",
        "J": "0",
    }


def audit(results):
    return {
        "quadratic_cuts": grid(results["pair"], True),
        "two_linear_cuts": grid(results["two"], False),
        "winding_loss_and_first_variations": variation(),
        "path_t_positive": forms(results["demo"]),
        "scope": "The ratio bound applies to positive local minima. The limiting path is only for the two cubics and violates stationarity.",
    }
