"""Independent field equations, action pullback and canonical profile checks for study 009."""

import argparse
import tomllib
from collections import Counter
from pathlib import Path

import sympy as sp

from physics_cas.curvature import Coupled, phi
from physics_cas.frame_maps import KEYS, Theory, x
from physics_cas.frames import read_theory
from physics_cas.geometry import Metric
from physics_cas.lab import encode, write_file

ROOT = Path(__file__).resolve().parents[1]


def charged_solution(check):
    v, r, z, p = sp.symbols("v r z p")
    f = (1 - 1 / r) ** 2
    y = sp.Rational(3, 2) / (r - 1)
    g = sp.Matrix(
        [[-f, 1, 0, 0], [1, 0, 0, 0], [0, 0, r**2 / (1 - z**2), 0], [0, 0, 0, r**2 * (1 - z**2)]]
    )
    A = (-1 / r, 0, 0, -z / 2)
    B = sp.cancel(1 - y**2 / 6)
    chi = sp.sqrt(6) * sp.atanh(y / sp.sqrt(6))
    check("distance", chi.diff(r) - y.diff(r) / B)
    for name, m, s, b in [("charged", g, y, 1 - phi**2 / 6), ("minimal", g * B, chi, 1)]:
        system = Coupled(Metric((v, r, z, p), m), A, s, b, 1, 1, 0)
        for _, eq in system.equations():
            check(name, eq)
        check("trace", system.ricci_scalar - (system.scalar_kinetic if name == "minimal" else 0))
    return {"outer_zero": str(1 + sp.sqrt(6) / 4), "minimal_R": str(sp.factor(system.ricci_scalar))}


def pullback(check):
    # Arbitrary, deliberately off-shell fields in five coordinates.
    axes = sp.symbols("v r z p w")
    r = axes[1]
    g = sp.diag(-((1 + r**2) ** 2), 1, r**2, 1, 1)
    potential = (r, 0, r**2, 0, 0)
    data = tomllib.loads((ROOT / "examples/frames/implicit.toml").read_text())

    def create(side, m, scalar):
        action = read_theory(5, data[side])
        return Coupled(
            Metric(axes, m),
            potential,
            scalar,
            *(f.subs(x, phi) for f in (action.B, action.K, action.Z, action.V)),
        )

    y = r + r**2
    omega = 1 / (1 + r)
    a, b = create("left", g, y), create("right", omega**2 * g, r)

    def density(s):
        B, K, Z, V = (s.evaluate(getattr(s, k)) for k in KEYS)
        return B * s.ricci_scalar / 2 - K * s.scalar_kinetic / 2 - Z * s.F2 / 4 - V

    measure = r * (1 + r**2)
    rate = omega.diff(r) / omega
    divergence = (measure * rate).diff(r) / measure
    check("boundary", omega**5 * density(b) - density(a) + 4 * divergence)
    for eq in a.metric_equation - omega**5 * b.metric_equation:
        check("metric", eq)
    for eq in a.maxwell - omega**5 * b.maxwell:
        check("maxwell", eq)
    check(
        "scalar",
        a.scalar_equation * y.diff(r)
        - omega**5 * (b.scalar_equation - rate * sp.trace(b.metric_equation)),
    )
    if not (a.scalar_equation and any(a.maxwell) and any(a.metric_equation) and divergence):
        raise ArithmeticError("Degenerate off-shell check")


def invariant_series(check):
    # Repeated exact differentiation d/ds instead of series reversion.
    G = (1 - 3 * x**2) ** (-sp.Rational(1, 3))
    rate = (1 - 3 * x**2) / sp.sqrt(1 + 45 * x**2)
    expected = [1, 0, 1, 0, -15, 0, sp.Rational(7696, 15), 0, -sp.Rational(475588, 21)]
    for k, c in enumerate(expected):
        check("taylor", G.subs(x, 0) - c * sp.factorial(k))
        if k < 8:
            G = sp.factor(rate * G.diff(x))


def scan(check):
    rows = []
    for d in range(3, 12):
        for xi in (sp.Integer(3), sp.Rational(d - 2, 4 * (d - 1)), sp.Rational(-1, 2)):
            B = 1 - xi * phi**2
            m = Theory.create(d, 0, (B, 1, 1, 0))
            # Each finite root of B is a genuine double pole of J, also for xi<0.
            c = sp.Rational(d - 1, d - 2)
            check("double_pole", sp.rem(sp.cancel(m.B**2 * m.metric), m.B, x) - 4 * c * xi)
            if m.distance.algebraic:
                raise ArithmeticError("A double pole is incompatible with algebraic distance")
            certificate = sp.Matrix(m.distance.witness)
            check("dual", certificate.dot(m.distance.target) - 1)
            if any(m.distance.matrix.T * certificate):
                raise ArithmeticError("Nonzero certificate residual")
            p = sp.Rational(d - 4, d - 2)
            if not p:
                check("conformal_invariance", m.powers["gauge"] - 1)
                continue
            rel = m.differential["gauge"]
            if not rel.obstruction:
                raise ArithmeticError("Missed a non-rational profile")
            u = rel.rate / p**2
            check("inverse", m.B - 4 * xi * (1 - c * u) / (u + 4 * xi * (1 - c * u)))
            rows.append(
                {
                    "dimension": d,
                    "xi": str(xi),
                    "degree": len(rel.denominator) - 1,
                    "coprime_test": rel.coprime_test,
                    "test": rel.obstruction,
                }
            )
    return rows


def calculate():
    checks = Counter()

    def check(label, diff):
        if sp.cancel(diff) != 0:
            raise ArithmeticError(f"{label}: {diff}")
        checks[label] += 1

    solution = charged_solution(check)
    pullback(check)
    invariant_series(check)
    rows = scan(check)
    return {"checks": dict(checks), "charged_solution": solution, "scan": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--json", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    result = calculate()
    if args.check and encode(result) != (ROOT / "reports/frames/controls.json").read_text():
        raise RuntimeError("Control report mismatch")
    if args.verify:
        from physics_cas.lean import verify

        print(
            verify(
                (ROOT / "examples/frames/DoublePole.lean").read_text(), theorem="Frames.doublePole"
            )
        )
    if args.json:
        write_file(args.json, encode(result))
    print("Checks", sum(result["checks"].values()))
