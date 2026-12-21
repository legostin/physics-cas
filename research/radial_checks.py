"""Independent tensor reductions, hidden-model forecasts and analytic exterior checks."""

import argparse
import json
from collections import Counter
from pathlib import Path

import sympy as sp

from physics_cas.curvature import Coupled, phi
from physics_cas.geometry import Metric
from physics_cas.lab import encode, write_file
from physics_cas.profiles import Profiles
from physics_cas.spherical import Shell, integrate
from physics_cas.taylor import Jet
from research import dilaton

ROOT = Path(__file__).resolve().parents[1]


def tensor(n, check):
    """Compute all components before assuming any radial ODE or charge first integral."""
    t, r, z, p, w, P = sp.symbols("t r z p w P")
    N, L, S, A = [sp.Function(name)(r) for name in ("N", "L", "S", "A")]
    G, U = [sp.Function(name)(phi) for name in ("G", "U")]
    if n == 2:
        axes = (t, r, z, p)
        angular = (1 / (1 - z**2), 1 - z**2)
        potential = (A, 0, 0, P * z)
    else:
        P = 0
        axes = (t, r, z, p, w)
        angular = (1 / (4 * z * (1 - z)), z, 1 - z)
        potential = (A, 0, 0, 0, 0)
    metric = Metric(axes, sp.diag(-N * L**2, 1 / N, *(r**2 * c for c in angular)))
    system = Coupled(metric, potential, S, 1, 1, G, U)
    # Evaluate the same mixed components symbolically, without specializing the fields.
    dn, dh = N.diff(r), L.diff(r) / L
    tt = n * (dn - (n - 1) * (1 - N) / r) / (2 * r)
    rr = tt + n * N * dh / r
    angular = (
        dn.diff(r) / 2
        + N * L.diff(r, 2) / L
        + 3 * dn * dh / 2
        + (n - 1) * (dn + N * dh) / r
        - (n - 1) * (n - 2) * (1 - N) / (2 * r**2)
    )
    g, v = [f.subs(phi, S) for f in (G, U)]
    E = A.diff(r) / L
    T = g * (E**2 + P**2 / r ** (2 * n)) / 2
    X = N * S.diff(r) ** 2 / 2
    diag = [tt + X + v + T, rr - X + v + T] + [angular + X + v - T] * n
    tag = f"tensor_{n + 2}d"
    for eq in system.metric_equation - sp.diag(*diag):
        check(tag, sp.cancel(eq) == 0)
    for i, eq in enumerate(system.maxwell):
        extra = (r**n * g * E).diff(r) / (r**n * L) if not i else 0
        check(tag, sp.cancel(eq + extra) == 0)
    scalar = (r**n * L * N * S.diff(r)).diff(r) / (r**n * L) - U.diff(phi).subs(phi, S)
    scalar += G.diff(phi).subs(phi, S) * (E**2 - P**2 / r ** (2 * n)) / 2
    check(tag, sp.cancel(system.scalar_equation - scalar) == 0)


def leading(check):
    """Vary the power of the interaction, sphere dimension and charge balance."""
    r, N, u = sp.Integer(2), sp.Rational(3, 4), sp.Rational(2, 3)
    for d, q, p in ((4, 1, 1), (4, 1, 2), (5, 1, 0), (7, 3, 0)):
        shell = Shell(d, r, q, p)
        n = shell.n
        for k in range(1, 7):
            m = 2 * k if q == p else k
            s = Jet.coordinate(0, m + 2)

            potential = s / 3 + s**2
            base = integrate(shell, N, u, Profiles(1 + 0 * s, potential), m + 2)
            changed = integrate(shell, N, u, Profiles(1 - 2 * s**k, potential), m + 2)
            # G=1-2 s^k. The first coefficient of W changes by 4 in the balanced case.
            a = (4 if q == p else 2 * (q * q - p * p)) / (2 * r ** (2 * n))
            dn = changed.norm - base.norm
            dh = changed.lapse - base.lapse
            dc = changed.clock - base.clock
            check("norm", dn.first == m + 1 and dn.c[m + 1] == -4 * r * a * u**m / (n * (m + 1)))
            check(
                "lapse", dh.first == m + 1 and dh.c[m + 1] == 2 * r * a * u**m / (n * N * (m + 1))
            )
            expected = (
                (4 * (n - 1) + 2 * r * base.clock.c[1]) * a * u**m / (n * N * (m + 1) * (m + 2))
            )
            check("clock", not any(dc.c[: m + 2]) and dc.c[m + 2] == expected)
            check("electric", (changed.electric - base.electric).first == k)


def analytic_rate(law, check):
    """Substitute the learned second-order equation in the original 5D parametrization."""
    from physics_cas.expressions import Expressions

    x, g, v = sp.symbols("x g v")
    G = (1 - 3 * x * x) ** (-sp.Rational(1, 3))
    J = (1 + 45 * x * x) / (1 - 3 * x * x) ** 2
    second = (G.diff(x, 2) * J - G.diff(x) * J.diff(x) / 2) / J**2
    rhs = Expressions((g, v)).parse(law["derivative"]["v"])
    check("analytic_5d", law["initial"] == {"g": "1", "v": "0"})
    check(
        "analytic_5d",
        law["derivative"]["g"] == "v" and law["gauge"] == "g" and law["energy"] == "0",
    )
    check("analytic_5d", sp.cancel((second - rhs.subs(g, G)) / G) == 0)


def calculate(directory):
    checks = Counter()

    def check(label, passed):
        if not passed:
            raise ArithmeticError(f"Failed {label}")
        checks[label] += 1

    def read(name):
        return json.loads((directory / (name + ".json")).read_text(encoding="utf-8"))

    def predictions(name, key):
        return read(name)["scenes"][key]["predictions"]

    for n in (2, 3):
        tensor(n, check)
    leading(check)
    # Geometry-only training data are a strict prefix of the independent exact solution.
    exterior = dilaton.coefficients(16)
    seen = dilaton.metric_only({k: a[:13] for k, a in exterior.items()})
    check("exterior_input", read("exterior") == seen and read("exterior_fit")["input"] == seen)
    (actual,) = predictions("exterior_test", "exterior").values()
    for key, values in exterior.items():
        for i, (v, w) in enumerate(zip(values, actual[key], strict=True)):
            check("exterior_extra" if i > 12 else "exterior_through_12", v == w)

    five = predictions("forecast", "new")
    for key, values in five["left"].items():
        for v, w in zip(values, five["branch1_log_rate_1"][key], strict=True):
            check("forecast_5d", v == w)
    check("control_5d", five["right"]["norm"] != five["left"]["norm"])
    analytic_rate(read("rate")["models"]["branch1_log_rate_1"]["flow"], check)

    balanced = read("ambiguous")
    check("isolated_fit", set(balanced["input"]["measurements"]) == {"balanced"})
    tested = read("predict")
    check("isolated_test", set(tested["input"]["sample"]["measurements"]) == {"magnetic"})
    check("retained", tested["survivors"] == ["branch1_rational_1"])
    check("rejected_at_5", tested["models"]["branch2_rational_1"]["first_failure"] == 5)
    original = predictions("dyon", "magnetic")
    new = predictions("branch_test", "magnetic")
    for idx, name in ((1, "quartic"), (2, "reciprocal")):
        for key, values in original[name].items():
            for v, w in zip(values, new[f"branch{idx}_rational_1"][key], strict=True):
                check("forecast_4d", v == w)
    check("separation", original["quartic"]["norm"][5] != original["reciprocal"]["norm"][5])
    for name, status in (
        ("short", "COINCIDENT"),
        ("scaled", "RECIPROCAL"),
        ("joint", "UNIQUE"),
        ("ambiguous", "RECIPROCAL"),
        ("recovered", "UNIQUE"),
        ("exterior_fit", "UNIQUE"),
    ):
        check("inverse_status", read(name)["status"] == status)
    return {"checks": dict(checks), "total": sum(checks.values()), "response_cases": 24}


def verify_lemmas():
    from physics_cas.lean import verify

    axioms = verify(
        (ROOT / "examples/radial/Inverse.lean").read_text(encoding="utf-8"),
        theorem="Radial.twoFluxes",
        also=("Radial.balanced", "Radial.response", "Radial.quadratic"),
    )
    print("LEAN_VERIFIED ·", ", ".join(axioms))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    output = calculate(args.directory)
    if args.verify:
        verify_lemmas()
    write_file(args.directory / "controls.json", encode(output))
    print(output["total"], "checks passed")
