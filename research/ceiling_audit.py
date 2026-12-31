"""Independent quadratic classification and exact checks of both physical reductions."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

import sympy as sp

from physics_cas.ceiling import check
from physics_cas.ceiling_cones import search, substitute, value


def quadratics():
    # On y > 0 minimise a*(x/y)^2 + b*x/y + d, then test the two axes.
    counts = Counter()
    for a, b, d, strict in product(range(-1, 8), range(-15, 9), range(-1, 8), (False, True)):
        form = {(2, 0): a, (1, 1): b, (0, 2): d}
        target = min(a, d) >= int(strict) and (b >= 0 or 4 * a * d - b * b >= int(strict))
        out = search(form, 2, 2, strict, 4, 8, 140)
        check(out["status"] == ("proved" if target else "counterexample"))
        if not target:
            x, y = out["point"]
            r = a * x * x + b * x * y + d * y * y
            check(x + y > 0 and min(x, y) >= 0 and r < int(strict) and str(r) == out["value"])
        counts[out["status"]] += 1
    return dict(counts)


def hessian():
    # Expand the actual orbit in multiplicative coordinates first.
    # Apply the log-direction twice, using the stationary identities last.
    i, j, s, u, a, w, h, p, c, v, e = sp.symbols("i j s U A W H P C v E")
    q = h + p
    d = p + q + 2 * c + 6 * e
    f = (
        i
        * j
        * s**6
        * (
            u * i**2 * j**2
            - 2 * (u + a) * i * j
            + w
            + h * i**2
            + s * (p * i**2 + q * j**2 - d)
            + s**2 * c * i**2 * j**2
        )
    )

    def move(g):
        return sum(x * g.diff(x) * t for x, t in ((i, v + Q(1, 4)), (j, v - Q(1, 4)), (s, 1)))

    def at(g):
        return (
            g.subs({i: 1, j: 1, s: 1})
            .subs(w, u + 2 * a + c + 7 * e - h)
            .subs(a, q + c + e / 2)
            .expand()
        )

    m = move(f)
    check(at(f) == e and at(m) == 0)
    k = p + q + 4 * c - 6 * e
    r = u + c - e
    t = 4 * (c - 21 * e) - 2 * h + q
    check(at(move(m)) == sp.expand(8 * r * v**2 + 4 * k * v + t / 2))
    return True


def geometry():
    # Use independent coordinates of the tilted plane, including the
    # translation along s. No use of the heat kernel or of numerical D.
    t, u, v, z, x, y, w, a = sp.symbols("t U V Z X Y w a")
    flat = u**2 + v**2 + z**2
    b = x - a * y + w * y
    r = flat + b**2 + y**2
    for sign in (1, -1):
        nxt = r.subs(
            {
                u: u * t**2,
                v: v * t**2,
                z: z * t**2,
                x: x / t,
                y: y / t,
                w: w + sign * (t**3 - t**-3),
            },
            simultaneous=True,
        )
        check(sp.expand(t**4 * r - nxt - (t**6 - 1) * (b - sign * y / t**3) ** 2 / t**2) == 0)
        check(
            sp.expand(t**8 * nxt - r - (t**12 - 1) * flat - (t**6 - 1) * (b + sign * y * t**3) ** 2)
            == 0
        )
    return True


def margins(p, tree):
    if "leaf" in tree:
        check(len(p) == 20 and min(p.values()) > 0)
        return [str(min(p.values()))]
    i, j, a, b = tree["ray"]
    return margins(substitute(p, i, j, a, b), tree["left"]) + margins(
        substitute(p, j, i, b, a), tree["right"]
    )


def cubic(results):
    random = Random(113)
    out = {}
    for name in ("demo", "edge", "outside", "integer"):
        r = results[name]
        n = Q(r["input"]["factor"])
        p = {tuple(k): Q(v) for v, *k in r["form"]["terms"]}
        for _ in range(128):
            h, t, z, s = [Q(random.randrange(0, 245), random.randrange(1, 27)) for _ in range(4)]
            e = (h + 2 * t + 2 * z + s) / (n - 48)
            c = z + 21 * e
            d = n * e - s
            k = d + 2 * c - 12 * e
            cost = 4 * z - h + t
            f = (3 * d - 2 * c - 9 * e) / 2
            a = t + h + c + e / 2
            check(value(p, (h, t, z, s)) == (z + 28 * e - h) * k * k - cost * (f * f + a * a))
        if name in ("demo", "edge"):
            out[name] = margins(p, r["tree"])
    return out


def audit(results):
    return {
        "binary_quadratics": quadratics(),
        "mixed_curvature": hessian(),
        "both_winding_squares": geometry(),
        "compiled_form_evaluations": 512,
        "leaf_minimum_coefficients": cubic(results),
        "scope": "Leading potential only. A counterexample to cubic positivity is not a physical state.",
    }
