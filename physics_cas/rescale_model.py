"""Assemble powers from primitive length and flux weights at zero wall amplitude."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil

from .casimir_shells import check

NAMES = ("X", "Y", "short", "dx", "dy", "n", "m", "G")
# Rounded centre from reports/dilation/origin.json. This is a ranking
# convention only. All eight exponents are unknown, including G and n.
ANCHOR = tuple(
    map(
        Q,
        (
            "1682355.25",
            "8276.374",
            "185.3066",
            "122.6173",
            "1243.5217",
            "93.23683",
            "196.49177",
            "0.0000000883",
            "0.000009946",
            "-0.000604",
        ),
    )
)
CHARGE = Q("248.0502134424")


@dataclass(frozen=True)
class Power:
    value: Q
    powers: tuple[int, ...]

    def __mul__(self, other):
        if not isinstance(other, Power):
            return Power(self.value * other, self.powers)
        v = (x + y for x, y in zip(self.powers, other.powers, strict=True))
        return Power(self.value * other.value, tuple(v))

    def __pow__(self, n):
        return Power(self.value**n, tuple(n * x for x in self.powers))


def base(x, index=None):
    return Power(Q(x), tuple(int(index == i) for i in range(8)))


def compile_model(s):
    """Unknown short-circle exponents are tied by homogeneity of the winding sum."""
    check(
        set(s) == {"mode", "strategy", "anchor"}
        and s["anchor"] in ("n", "m", "G")
        and s["strategy"] in ("reference", "flat", "strict", "leading"),
        "Укажите стратегию и нормировку по одному из трёх потоков",
    )
    k = s["strategy"]
    X, Y, U, V, F, W, Z, x, y, w = (
        base(z, j) for z, j in zip(ANCHOR, (0, 1, 2, 2, 2, 2, 2, 3, 4, None), strict=True)
    )
    n, m, G = base(Q(2, 3), 5), base(Q(2, 3), 6), base(79966, 7)
    a = F * (X * Y) ** -1 * 4
    ell = (U * V * F * Z) ** -1 * (8 * CHARGE)
    wall = (Z * (X * U) ** 2) ** -1 * (2 * CHARGE / 3)
    u = n * (X * V * W * Z) ** -1 * CHARGE
    v = m * (Y * U * W * Z) ** -1 * CHARGE
    electric = G * (X * Y * F * Z) ** -1 * CHARGE
    # Preserve the ratio inside (a - ell)^2. The two contributions
    # (a - ell)^2 and ell^2 w^2 consequently have the same weight.
    mis = Power(((a.value - ell.value) ** 2 + (ell.value * w.value) ** 2) / 4, (ell**2).powers)
    shear = (1 + w.value**2) / 4
    terms = {
        "H": wall,
        "u2": u**2 * Q(1, 4),
        "v2": v**2 * Q(1, 4),
        "electric": electric**2 * Q(1, 4),
        "mismatch": mis,
        "dx2": (ell * x) ** 2 * shear,
        "dy2": (ell * y) ** 2 * shear,
        "ux": u * ell * w * x * Q(-1, 2),
        "vy": v * ell * w * y * Q(1, 2),
        "Gxy": electric * ell * x * y * Q(-1, 2),
        "xy2": (ell * x * y) ** 2 * Q(1, 4),
    }
    rows = [
        ["ratio", 0, 0, *(a * ell**-1).powers],
        ["normalization", 0, 3, *base(1, NAMES.index(s["anchor"])).powers],
    ]
    for name, term in terms.items():
        price = ceil(10**20 * abs(term.value) / wall.value)
        if k == "flat":
            price = 1
        if k == "strict" or k == "leading":
            if k == "leading" and name not in ("H", "u2", "v2", "electric"):
                continue
            price = 0
        rows.append([name, price, 0, *(term * U**11).powers])
    volume = X * Y * U * V * F * W * Z
    readings = {
        "potential": U**-11 * volume**-1,
        "gaugeSquared": Z * volume**-1,
        "planckSquared": volume,
        "nm": n * m,
        "mG": m * G,
    }
    return {
        "mode": "fit",
        "axes": list(NAMES),
        "equations": rows,
        "readings": [[name, *term.powers] for name, term in readings.items()],
    }
