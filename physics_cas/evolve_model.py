"""Compile two-field spectra to a Hessian enclosure and absolute fourth moments.

Field components X are in signal units. The potential is P² Σ c_w
(1−cos(w·X/P)), including both signs of w when a Laurent expansion is used.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import ceil, comb, factorial, floor, isqrt

from . import vacuum
from .levels_models import number
from .mixing_cover import TAU_HI, TAU_LO, check
from .shield import study as shield_study
from .shield_fourier import Group
from .vacuum_series import Box, truncate, walks


def point(x):
    return Box(x, x)


def outward(box, grid=10**46):
    return Box(Q(floor(grid * box.lo), grid), Q(ceil(grid * box.hi), grid))


def root(x, digits=35):
    check(x >= 0)
    q = 10**digits
    lo = Q(isqrt(x.numerator * q * q // x.denominator), q)
    return Box(lo, lo if lo**2 == x else lo + Q(1, q))


def exp_box(x):
    check(0 <= x <= 1)
    p = z = Q(1)
    for k in range(1, 41):
        p = p * x / k
        z += p
    return outward(Box(z, z + 2 * p * x / 41))


def coupling(G):
    # From ρφ = c²/(8πG) (|dχ/ds|² + 2 V) with s in seconds.
    # Map one eV^4 of physical energy density to the coefficient of the
    # mechanical potential per squared dimensionless field, in day^-2.
    c = 299792458
    ev = Q("1.602176634e-19")
    h = Q("6.62607015e-34")
    f = 2 * G * 86400**2 * ev / c**2 * (ev / (h * c)) ** 3
    return Box(TAU_LO**4 * f, TAU_HI**4 * f)


@dataclass(frozen=True)
class Potential:
    matrix: tuple
    moments: tuple
    radius_sq: Q
    budget: Box
    signed: bool
    details: dict

    def record(self):
        return self.details | {
            "matrix": [b.record() for b in self.matrix],
            "moments": list(map(str, self.moments)),
            "radius_sq": str(self.radius_sq),
            "budget": self.budget.record(),
            "signed": self.signed,
        }


def finite(spec):
    check(isinstance(spec, dict) and spec.keys() == {"modes", "radius_sq", "budget"})
    modes = spec["modes"]
    check(isinstance(modes, list) and 1 <= len(modes) <= 64)
    radius, energy = number(spec["radius_sq"]), number(spec["budget"])
    check(radius > 0 and energy > 0)
    A = B = C = Q(0)
    d = [Q(0)] * 5
    signed = False
    for row in modes:
        check(isinstance(row, list) and len(row) == 3)
        x, y, v = map(number, row)
        check(v != 0 and (x or y))
        signed |= v < 0
        A += x * x * v
        B += x * y * v
        C += y * y * v
        for i in range(5):
            d[i] += abs(v) * abs(x) ** i * abs(y) ** (4 - i)
    return Potential(
        tuple(map(point, (A, B, C))), tuple(d), radius, point(energy), signed, {"count": len(modes)}
    )


def fourth(group, p, q, t, L, stop):
    """Absolute moments up to degree four. No cancellation by unknown signs."""
    total = [Q(0)] * 5
    for k in range(L, stop + 1):
        factor = Q(factorial(L), factorial(k)) * t ** (k - L)
        for i in range(k + 1):
            j = k - i
            for u, v in product(range(-i, i + 1, 2), range(-j, j + 1, 2)):
                if (u or v) and group.survives((u, v)):
                    w = comb(k, i) * comb(i, (u + i) // 2) * comb(j, (v + j) // 2)
                    c = w * factor * abs(p) ** i * abs(q) ** j
                    for h in range(5):
                        total[h] += c * abs(u + v) ** h * abs(v - u) ** (4 - h)
    n = stop + 1
    check(8 * t * (n + 1) ** 3 <= n**4)
    error = 2 * Q(4**n * n**4 * factorial(L), factorial(n)) * t ** (n - L)
    return [v + error for v in total]


def sector(spec):
    check(
        isinstance(spec, dict)
        and spec.keys() == {"source", "scheme", "D", "scale", "height_ev", "G", "response"}
    )
    parent = vacuum.study(spec["source"])
    src = parent["input"]["source"]
    check("probe" in src and "field" in parent["input"])
    probe = src["probe"]
    group = Group.parse(spec["scheme"])
    match = [r for r in parent["groups"] if r["scheme"] == group.record()]
    check(
        match and match[0]["positive_fourier"],
        "Нужен сдвиг на пол-оборота по отрицательному направлению",
    )
    L = match[0]["start"]
    D, lam, mass, G, response = (
        number(spec[k]) for k in ("D", "scale", "height_ev", "G", "response")
    )
    lo, hi = map(Q, parent["coupling"])
    check(lo <= D <= hi and 0 < lam <= number(parent["input"]["limit"]) and 0 < 4 * lam**2 <= 1)
    check(mass > 0 and G > 0 and response > 0)
    profile = shield_study(src)["response"]["profile"]
    check(profile["clock"] == ["-1", "-1"], "Нужен фиксированный оптический отклик −1")
    t = (1 + abs(D)) * lam**2
    x = (abs(D) - 1) / (abs(D) + 1)
    p, q = (x, -1) if D > 0 else (-1, x)
    # Keep increasing the cutoff on the admissible t interval until the
    # factor-two tail bound also holds for moments of degree four.
    stop = L + 7
    while 8 * t * (stop + 2) ** 3 > (stop + 1) ** 4:
        stop += 1
    tables = {k: walks(group, k) for k in range(L, stop + 1)}
    powers, H, errors = truncate(tables, L, D > 0, point(x), point(t))
    moment = fourth(group, p, q, t, L, stop)
    z = mass**4 * group.order * t**L / (factorial(L) * lam**2)
    mult = exp_box(4 * lam**2) * coupling(G).scale(z)
    K = tuple(outward(v.scale(t**h) * mult) for v, h in zip(H, powers, strict=True))
    d = tuple(outward(point(v * mult.hi)).hi for v in moment)
    # The benchmark uses the same local reference density as study 073.
    rho_si = Q("0.4e15") * Q("1.602176634e-19")
    gain = 4 * TAU_HI * G * rho_si * 86400**2 * 10**18 * response / 299792458**2
    check(gain == number(probe["gain"]), "Нормировка энергии не совпадает с исходной моделью")
    E = number(probe["fraction"]) * gain
    # The inherited gain is specified using the upper bound for 2π.
    budget = Box(E * TAU_LO / TAU_HI, E)
    meta = {
        "first": L,
        "last": stop,
        "t": str(t),
        "x": str(x),
        "prefactor": outward(mult).record(),
        "series_tail": [str(outward(point(e)).hi) for e in errors],
        "profile": src["profile"],
        "scheme": group.record(),
        "D": str(D),
        "scale": str(lam),
        "height_ev": str(mass),
        "sign": -1,
        "response": str(response),
    }
    return Potential(K, d, response * 10**18 * lam**2, budget, False, meta)


def compile_model(spec):
    check(isinstance(spec, dict) and len(spec) == 1 and spec.keys() <= {"sector", "finite"})
    z = sector(spec["sector"]) if "sector" in spec else finite(spec["finite"])
    a, b, c = z.matrix
    check(
        a.lo > 0 and c.lo > 0 and a.lo * c.lo > b.absolute().hi ** 2,
        "Не доказана положительная определённость матрицы масс",
    )
    return z
