"""Independent analytic controls and an interval application to saved minima."""

import json
from fractions import Fraction as Q
from itertools import product
from random import Random

import sympy as sp

from physics_cas import dilation, tradeoff
from physics_cas.ceiling import check
from physics_cas.flux_bounds import emit
from physics_cas.vacuum_series import Box

from .tradeoff_inputs import ROOT


def grid():
    # N/D when both are linear and the denominator is fixed on the section.
    # The extreme numerator uses just one axis of greatest or least return.
    rand = Random(115)
    for _ in range(128):
        b, w, c = [rand.randrange(1, 12) for i in range(3)]
        d, m, n = [rand.randrange(-12, 13) for i in range(3)]
        direction = rand.choice(("max", "min"))
        r = tradeoff.study(
            {
                "mode": "form",
                "axes": ["x", "y", "e"],
                "direction": direction,
                "weights": [b, w, c],
                "order": 1,
                "numerator": [[d, 1, 0, 0], [m, 0, 1, 0], [n, 0, 0, 1]],
                "denominator": [[b, 1, 0, 0], [w, 0, 1, 0], [c, 0, 0, 1]],
            }
        )
        v = (max if direction == "max" else min)(Q(d, b), Q(m, w))
        check(r["status"] == "optimal")
        a, t = r["winner"]["curve"]
        check(list(map(Q, a)) == [v, n - c * v] and t == ["1", "0"])
        sign = "constant" if n == c * v else "nonincreasing" if n < c * v else "nondecreasing"
        check(r["winner"]["monotonicity"]["status"] == sign)
    return 128


def quadratic(r):
    # Independent known optimum from minimisation with a Lagrange multiplier.
    curve = r["winner"]["curve"]

    def score(t):
        a, b = (sum(Q(k) * t**j for j, k in enumerate(f)) for f in curve)
        return a / b

    a, b, c = r["input"]["weights"]
    for s, e in product(range(10), repeat=2):
        if not s + e:
            continue
        d = s + c * e
        check(score(Q(e, d)) == (Q(s * s, a * a + b * b) + e * e) / (d * d))
    return 99


def identities(r):
    e, z, h, p, a, l, w = sp.symbols("e z h p a l w")
    C = z + 21 * e
    N = h + 2 * p
    D = N + 2 * C + 6 * e
    A = h + p + C + e / 2
    J = 4 * z - h + p
    K = N + 4 * C - 6 * e
    Z = C + 7 * e - h
    R = a * a / 4 + C - e
    B = K**2 - (C - e) * J
    x = l / a - 1
    check(sp.cancel(x * (K**2 - R * J) - (x * B - a * (l - a) * J / 4)) == 0)
    residual = (
        4020 * e * e + 9 * e * h + 54 * e * p + 362 * e * z + 2 * h * z + 5 * p * z + 8 * z * z
    )
    check(sp.expand(B - 2 * A * D - N * Z - residual) == 0)
    check(sp.expand(J + 3 * p - (D - 104 * e + 2 * Z + 2 * p)) == 0)
    c = sp.Symbol("c")
    check(
        sp.expand(
            2 * c * (D - 104 * e)
            - J
            - 3 * p
            - ((2 * c + 1) * h + (4 * c - 4) * (p + z) - 112 * c * e)
        )
        == 0
    )
    top, bot = (sum(Q(k) * w**j for j, k in enumerate(row)) for row in r["winner"]["curve"])
    check(sp.expand(top - (1 - 5 * w) * (1 - 48 * w)) == 0 and bot == 3 - 16 * w - 60 * w**2)
    check(sp.expand(16 * bot - (12 + 143 * w) * (bot + top) - 39 * w**2 * (173 - 660 * w)) == 0)
    check(
        sp.expand(bot * (4 + 123 * w) - (3 + 128 * w) * (bot + top) - 6084 * w**2 * (1 - 5 * w))
        == 0
    )
    check(sp.expand(top.diff(w) * bot - top * bot.diff(w) + 13 * (540 * w * w - 120 * w + 11)) == 0)
    return True


def application(name):
    data = json.loads((ROOT / f"reports/dilation/{name}.json").read_text())
    row = data["row"]
    s = dilation.extract(data["observables"], "ratio").scale(16)
    r = dilation.extract(row, "energy") * dilation.inverse(dilation.extract(row, "casimir"))
    check(r.lo > 0 and 104 * r.hi < 1)
    # Direct interval arithmetic, no assumption of monotonicity needed.
    one = Box(Q(1), Q(1))
    base = one.scale(3) - r.scale(16) - r.power(2).scale(60)
    head = (one - r.scale(5)) * (one - r.scale(48))
    floor = base.scale(16) * dilation.inverse(base + head)
    check(12 + 143 * r.hi < floor.lo and floor.hi < s.lo and s.hi < 16)
    return {"flux": row["flux"], "r": emit(r, 15), "s": emit(s, 12), "floor": emit(floor, 12)}


def audit(results):
    return {
        "linear_optima": grid(),
        "quadratic_checks": sum(quadratic(results[k]) for k in ("purity", "weight")),
        "physical_identities": identities(results["demo"]),
        "intervals_109": [application(name) for name in ("origin", "middle", "small")],
        "scope": "The optimum of the rational relaxation need not be attainable in the leading potential. Census comparison is a separate numerical check.",
    }
