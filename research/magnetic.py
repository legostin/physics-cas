"""Exact reproducible computations for research/002-magnetic.md."""

import json
from pathlib import Path

import sympy as sp

from physics_cas.magnetic import (
    L,
    P,
    Q,
    QuadraticSymbol,
    compatible_fields,
    prolong,
    x,
    y,
)
from research import integer_jets

a, b, c, d = sp.symbols("a b c d")
t, h, u, w, z = sp.symbols("t h u w z")
f, g, j, n, o, p = sp.symbols("f g j n o p")
ell, theta = sp.symbols("ell theta")
R = x**2 + y**2
parabolic = L * Q
general = a * (P**2 - Q**2) + b * P * Q + c * L**2 + d * L * P
basis = [1, x, y, x**2, x * y, y**2, x**-3, y**-3, 1 / R, x / R, y / R]


def pair(A, C):
    return tuple(QuadraticSymbol.from_polynomial(k) for k in (A, C))


def obstruction():
    """Full fifth-order determinant and fourth-order elimination without division."""
    symbols = pair(parabolic, general)
    big = prolong(symbols, 5)
    small = prolong(symbols, 4)
    if big.shape != (20, 20) or small.shape != (12, 14):
        raise ArithmeticError("Unexpected jet dimensions")

    def det(matrix):
        exact = matrix.to_DM()
        return exact.domain.to_sympy(exact.det())

    def checked(matrix, order, col=None):
        # Compare every coefficient with an independently constructed integer polynomial.
        poly = sp.Poly(det(matrix), x, y, a, b, c, d)
        if poly.as_dict() != integer_jets.determinant(order, col):
            raise ArithmeticError("Jet determinants disagree")
        return poly.as_expr()

    full = checked(big, 5)
    polar = sp.Poly(full.subs(c, 1), x, y)
    two = sp.Poly(full.subs({c: 0, d: 1}), x, y)
    coefficients = {
        "c=1, x^13 y^2": polar.nth(13, 2),
        "c=1, x^12 y^3": polar.nth(12, 3),
        "c=1 d=0, x^12 y^2": polar.nth(12, 2).subs(d, 0),
        "c=0 d=1, x^7": two.nth(7, 0),
        "c=0 d=1, x^6 y": two.nth(6, 1),
    }
    minor_polys = [checked(small[:, [j, *range(3, 14)]], 4, j) for j in range(3)]
    minors = {}
    for name, case in [
        ("c=1 a=b=0", {c: 1, a: 0, b: 0}),
        ("c=d=0", {c: 0, d: 0}),
    ]:
        minors[name] = [str(sp.factor(poly.subs(case))) for poly in minor_polys]
    return {
        "matched_integer_coefficients": [
            len(p.as_ordered_terms()) if p != 0 else 0 for p in [full, *minor_polys]
        ],
        "jet5_selected_coefficients": {k: str(sp.factor(v)) for k, v in coefficients.items()},
        "jet4_gradient_and_Bxx_minors": minors,
    }


def partial(expr, axis):
    """Local derivatives of log(r) and angle on a sector away from the origin."""
    angular = -y if axis == x else x
    return expr.diff(axis) + (axis * expr.diff(ell) + angular * expr.diff(theta)) / R


def determinant(A, C, field, k, s):
    """Check the Killing and strain equations, keeping every homogeneous solution."""
    k1, k2 = k[0] + f * y + g, k[1] - f * x + j
    s1, s2 = s[0] + n * y + o, s[1] - n * x + p
    for symbol, left, right in zip(pair(A, C), (k1, s1), (k2, s2)):
        actual = partial(left, x), partial(right, y), partial(left, y) + partial(right, x)
        if any(sp.cancel(v - target) != 0 for v, target in zip(actual, symbol.strain(field))):
            raise ArithmeticError(f"Incorrect linear part for {field}, {symbol}")
    return sp.expand(k1 * s2 - k2 * s1)


def witnesses():
    """Extract coefficients that cannot all vanish in each nontrivial branch."""
    values = {}
    k0 = sp.Matrix([x * y, -(y**2 + 3 * x**2) / 2])
    s0 = sp.Matrix([-(x**2 + 3 * y**2) / 2, x * y])
    polar = sp.Matrix([y * R, -x * R])
    mixed = sp.Matrix([-x, y])
    cart = sp.Matrix([0, 2 * x])
    # Constant B with a parabolic first integral. Work downwards in total degree.
    uniform = determinant(
        parabolic, general, t, t * k0, t * (c * polar + d * s0 + b * mixed + 2 * a * cart)
    )
    values["parabolic_uniform"] = [uniform.coeff(x, i).coeff(y, j) for i, j in [(0, 5), (4, 0)]]
    low = uniform.subs({c: 0, d: 0})
    values["parabolic_cartesian_uniform"] = [low.coeff(x, i).coeff(y, 3 - i) for i in [3, 0, 2]]
    # One angular square. The d=0 branch includes the polar case a=0.
    inv = sp.Matrix([x / y**2, 1 / y])
    laurent = determinant(
        parabolic,
        L**2 + a * (P**2 - Q**2),
        t + h / y**3,
        t * k0 + h * inv,
        t * (polar + 2 * a * cart) + h * sp.Matrix([(x * x - 2 * a) / y**2, 2 * x / y]),
    )
    values["parabolic_angular_inverse"] = [laurent.coeff(y, -3)]
    logk = sp.Matrix([-theta, -ell])
    logs = sp.Matrix([-ell, theta])
    radial = determinant(
        parabolic,
        L**2 + d * L * P,
        t + h / R,
        t * k0 + h * logk,
        t * (polar + d * s0) + h * (2 * ell * sp.Matrix([y, -x]) + d * logs),
    )
    values["parabolic_angular_radial"] = [radial.coeff(ell, 2)]
    # Two perpendicular parabolic symbols. Rotate the numerator to u*x.
    pp = determinant(
        parabolic,
        L * P,
        t + (h + u * x) / R,
        t * k0 + h * logk + u * sp.Matrix([y * (ell - 1), -x * ell]),
        t * s0 + h * logs + u * sp.Matrix([-x - y * theta, x * theta]),
    )
    values["two_parabolic"] = [
        pp.coeff(ell, 2),
        pp.subs(h, 0).coeff(ell, 1).coeff(x, 2).coeff(y, 0),
    ]
    # Parabolic with a Cartesian symbol. First allow arbitrary orientation.
    linear = sp.Matrix([x * x * y / 2 + y**3 / 6, -x * y * y / 2 - 5 * x**3 / 6])
    slin = sp.Matrix([-R / 2, x * y])
    pc = determinant(
        parabolic,
        general.subs({c: 0, d: 0}),
        t + u * x,
        t * k0 + u * linear,
        t * (b * mixed + 2 * a * cart) + u * (b * slin + sp.Matrix([0, 2 * a * x**2])),
    )
    values["parabolic_cartesian_linear"] = [pc.coeff(x, 5), pc.subs(b, 0).coeff(x, 4).coeff(y, 1)]
    # Aligned Cartesian symbol P² (a=1/2 modulo the Hamiltonian).
    quad = sp.Matrix(
        [5 * x**3 * y / 3 + x * y**3, -5 * x**2 * y**2 / 2 - y**4 / 4 - 35 * x**4 / 12]
    )
    aligned = determinant(
        parabolic,
        P**2,
        t + u * x + w * (5 * x**2 + y**2) + h / y**3,
        t * k0 + u * linear + w * quad + h * inv,
        t * cart + sp.Matrix([2 * w * y**3 / 3 - h / y**2, 10 * w * x**3 / 3 + u * x**2]),
    )
    values["parabolic_cartesian_aligned"] = [aligned.coeff(y, -3), aligned.coeff(x, 6).coeff(y, 1)]
    # Cartesian with an angular square, or with another Cartesian symbol.
    cr = sp.Matrix([2 * y**3 / 3, 2 * x**3 / 3])
    sr = sp.Matrix([-(x**3) / 3 - x * y**2, x**2 * y + y**3 / 3])
    ca = determinant(
        P**2,
        L**2 + b * P * Q,
        t + w * R,
        t * cart + w * cr,
        (t + w * R / 2) * polar + b * (t * mixed + w * sr),
    )
    values["cartesian_angular"] = [
        ca.coeff(x, 7).coeff(y, 1),
        ca.subs(w, 0).coeff(x, 3).coeff(y, 1),
    ]
    cap = determinant(
        P**2,
        L**2,
        t + w * R + h / x**3 + z / y**3,
        t * cart + w * cr + sp.Matrix([-z / y**2, -h / x**2]),
        (t + w * R / 2) * polar
        + sp.Matrix([-2 * h * y / x + z * x**2 / y**2, -h * y**2 / x**2 + 2 * z * x / y]),
    )
    values["cartesian_angular_inverse"] = [cap.coeff(x, -3), cap.coeff(y, -3)]
    cc = determinant(
        P**2,
        P * Q,
        t + u * x + w * R,
        t * cart + w * cr + sp.Matrix([0, u * x**2]),
        t * mixed + w * sr + u * slin,
    )
    values["two_cartesian"] = [
        cc.coeff(x, 6),
        cc.subs(w, 0).coeff(x, 4),
        *(cc.subs({w: 0, u: 0}).coeff(axis, 2) for axis in (x, y)),
    ]
    return {k: [str(sp.factor(v)) for v in row] for k, row in values.items()}


def run():
    cases = {
        "mixed": (parabolic, L**2 + L * P + P**2 + P * Q),
        "angular_shift": (parabolic, L**2 + L * P),
        "elliptic": (parabolic, L**2 + P**2),
        "two_parabolic": (parabolic, L * P),
        "aligned": (parabolic, P**2),
        "cartesian_polar": (P**2, L**2),
        "two_cartesian": (P**2, P * Q),
    }
    return {
        "format": "physics-cas/magnetic/1",
        "sympy": sp.__version__,
        "status": "SYMBOLIC",
        "scope": "Necessary PDE conditions and coefficient identities only. See research/002-magnetic.md.",
        "trial_basis": list(map(str, basis)),
        "inverse_search": [
            {
                "name": name,
                "symbols": [str(A), str(C)],
                "compatible_span": list(map(str, compatible_fields(pair(A, C), basis))),
            }
            for name, (A, C) in cases.items()
        ],
        **obstruction(),
        "strain_determinant_witnesses": witnesses(),
    }


if __name__ == "__main__":
    path = Path("build/magnetic.json")
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(run(), indent=2) + "\n")
    print(path)
