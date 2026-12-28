"""Half-period stationary points, their absolute energies and reflected Hessians.

The affine change X_i = P*pi*s_i + (-1)^s_i xi_i preserves the clock
exactly. Motion is expanded in xi. A constant shift of the potential is
part of the physical energy and must be retained.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial

from .evolve_model import Box, outward, point, root
from .levels_models import number
from .mixing_cover import check
from .shield_fourier import Group


@dataclass(frozen=True)
class Support:
    weights: dict
    tail: Q
    tail2: Q
    parity: bool


def enumerate_modes(spec, model):
    check(not model.signed, "Нужны положительные веса исходного потенциала")
    support = {}
    if "finite" in spec:
        for row in spec["finite"]["modes"]:
            a, b, c = map(number, row)
            check(a.denominator == b.denominator == 1, "Для полуоборотов нужны целые частоты")
            key = int(a), int(b)
            support[key] = support.get(key, point(Q(0))) + point(c)
        return Support(support, Q(0), Q(0), all((x - y) % 2 == 0 for x, y in support))
    info = model.details
    group = Group.parse(info["scheme"])
    t, x = Q(info["t"]), Q(info["x"])
    base = Box(*map(Q, info["prefactor"]))
    check(base.lo >= 0)
    L, end = info["first"], info["last"]
    positive = Q(info["D"]) > 0
    for n in range(L, end + 1):
        coeff = Q(factorial(L), factorial(n)) * t ** (n - L)
        for i in range(n + 1):
            j = n - i
            z = coeff * comb(n, i) * x ** (i if positive else j)
            for u, v in product(range(-i, i + 1, 2), range(-j, j + 1, 2)):
                if (u > 0 or (u == 0 and v > 0)) and group.survives((u, v)):
                    check((v if positive else u) % 2 == 0)
                    w = (u + v, v - u)
                    mass = 2 * comb(i, (i + u) // 2) * comb(j, (j + v) // 2) * z
                    support[w] = support.get(w, point(Q(0))) + base.scale(mass)
    n = end + 1
    check(8 * t * (n + 1) <= n**2)
    tail = base.hi * 2 * Q(4**n * factorial(L), factorial(n)) * t ** (n - L)
    return Support(support, tail, tail * n * n, True)


def inertia(matrix):
    a, b, c = matrix
    det = a * c - b.absolute().power(2)
    if det.hi < 0:
        return "saddle"
    if det.lo > 0:
        if a.lo > 0 or c.lo > 0:
            return "minimum"
        if a.hi < 0 or c.hi < 0:
            return "maximum"
    return "open"


def instability(matrix):
    """E-folding time of the linearized unstable mode, when resolved."""
    a, b, c = matrix
    v = (a - c).absolute().power(2) + b.absolute().power(2).scale(4)
    t = (Box(root(v.lo).lo, root(v.hi).hi) - a - c).scale(Q(1, 2))
    if t.lo <= 0 or root(t.lo).lo == 0:
        return None
    return outward(Box(1 / root(t.hi).hi, 1 / root(t.lo).lo)).record()


@dataclass(frozen=True)
class Chart:
    shift: tuple
    matrix: tuple
    height: Box
    path: Q

    @property
    def orientation(self):
        return (-1) ** sum(self.shift)

    def record(self):
        return {
            "shift": list(self.shift),
            "orientation": self.orientation,
            "matrix": [z.record() for z in self.matrix],
            "inertia": inertia(self.matrix),
            "growth_days": instability(self.matrix),
            "height": self.height.record(),
            "center_path": str(self.path),
        }


def chart(model, support, shift):
    i, j = shift
    if i == j and (i == 0 or support.parity):
        # w_1 and w_2 have the same parity in the two-angle lift.
        path = Q(0) if i == 0 else corridor(model, support, shift)
        return Chart(shift, model.matrix, point(Q(0)), path)
    s = (-1) ** (i + j)
    A = B = C = h = point(Q(0))
    for (u, v), coeff in support.weights.items():
        f = (-1) ** ((i * u + j * v) % 2)
        if f < 0:
            h += coeff
        A += coeff.scale(f * u * u)
        B += coeff.scale(s * f * u * v)
        C += coeff.scale(f * v * v)
    eps = Box(-support.tail2, support.tail2)
    matrix = tuple(outward(z + eps) for z in (A, B, C))
    height = outward((h + Box(Q(0), support.tail)).scale(4 * model.radius_sq))
    return Chart(shift, matrix, height, corridor(model, support, shift))


def corridor(model, support, shift):
    # A straight path from zero to the stationary point. Even harmonics
    # can have a barrier along it despite costing zero at the endpoint.
    i, j = shift
    mass = sum((v.hi for (a, b), v in support.weights.items() if i * a + j * b), Q(0))
    return outward(point(4 * model.radius_sq * (mass + support.tail))).hi


def symmetry(support, c):
    """A finite Fourier equality is sufficient for all-time optical identity."""
    i, j = c.shift
    if c.height.lo > 0 or any(
        (i * u + j * v) % 2 and w.lo > 0 for (u, v), w in support.weights.items()
    ):
        return "broken"
    if not (i or j) or i == j and support.parity:
        return "exact"
    if support.tail:
        return "open"

    # Collapse opposite harmonics before comparing reflection orbits.
    def coefficients(reflect):
        out = {}
        for (u, v), w in support.weights.items():
            check(w.lo == w.hi)
            if reflect:
                u, v = (-u if i else u), (-v if j else v)
            key = max((u, v), (-u, -v))
            out[key] = out.get(key, Q(0)) + w.lo
        return out

    return "exact" if coefficients(False) == coefficients(True) else "broken"
