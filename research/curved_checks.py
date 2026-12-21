"""Alternative radial equations, symbolic orders and real chart controls for study 007."""

import argparse
import tomllib
from pathlib import Path

import sympy as sp

from physics_cas import curved
from physics_cas.curvature import Coupled, phi
from physics_cas.geometry import Metric
from physics_cas.lab import encode, write_file

ROOT = Path(__file__).resolve().parents[1]
v, r, z, p, M, Q, P, L, H, s, b, c, d, n = sp.symbols("v r z p M Q P L H s b c d n")
C = P**2 + Q**2


def angular(f, B, dB, Z):
    return B * (f.diff(r, 2) / 2 + (1 - f) / r**2) + (f.diff(r) / 2 - f / r) * dB - Z * C / r**4


def radial_reduction(check):
    # Arbitrary functions of r and phi, before inserting any metric coefficients.
    f = sp.Function("f")(r)
    y = sp.Function("y")(r)
    B, Z, V = [sp.Function(name)(phi) for name in ("B", "Z", "V")]
    metric = Metric(
        (v, r, z, p),
        [[-f, 1, 0, 0], [1, 0, 0, 0], [0, 0, r**2 / (1 - z**2), 0], [0, 0, 0, r**2 * (1 - z**2)]],
    )
    sys = Coupled(metric, (-Q / r, 0, 0, P * z), y, B, 1, Z, V)
    B, Z = B.subs(phi, y), Z.subs(phi, y)
    E = sys.metric_equation
    check("radial_reduction", E[0, 1] + B.diff(r, 2) + y.diff(r) ** 2)
    check("radial_reduction", sys.maxwell[0] + Q * Z.diff(r) / r**2)
    check("radial_reduction", E[2, 2] - E[0, 0] - angular(f, B, B.diff(r), Z))
    for value in sys.identities:
        check("general_covariance", value)


def all_orders(check):
    # Y stands for H/(r-s)^n. The derivative acts on the symbol Y by the power rule.
    Y, x, U = sp.symbols("Y x U")

    def derivative(expr):
        return expr.diff(r) - expr.diff(Y) * n * Y / (r - s)

    beta = n / (2 * (2 * n + 1))
    B = 1 - beta * Y**2
    check("all_orders", derivative(derivative(B)) + derivative(Y) ** 2)
    f = 1 - 2 * M / r + b / r**2 + d / r**3 - c * r**2
    residual = angular(f, B, derivative(B), 1)
    # Under x=1/r, U=x^(2n-2)/(1-s*x)^(2n+1), so Y²=H² x²(1-s*x) U.
    reduced = sp.cancel(r**4 * residual).subs({r: 1 / x, Y**2: H**2 * x**2 * (1 - s * x) * U})
    polynomial = x**2 * (2 * b + 5 * d * x) * (1 - s * x) + n * (
        2 - 6 * M * x + 4 * b * x**2 + 5 * d * x**3
    )
    right = (2 * b - C + 5 * d * x) - beta * H**2 * U * polynomial
    check("all_orders", reduced - right)
    check("all_orders", polynomial.subs(x, 0) - 2 * n)
    for order in (1, 2, 3, 5, 9):
        value = residual.subs({n: order, Y: H / (r - s) ** order})
        transformed = right.subs(
            {n: order, U: x ** (2 * order - 2) / (1 - s * x) ** (2 * order + 1)}
        )
        check("explicit_orders", value * r**4 - transformed.subs(x, 1 / r))


def radial_solution(check):
    # Compare directly with the reduced static equations, independent of the
    # solver's basis or its representation of the quartic coupling.
    f = (1 - M / r) ** 2 - L * r**2 / 3
    y = H / (r - M)
    B = 1 - y**2 / 6
    a = -L * M**2 / (6 * H**2)
    V = L + a * y**4
    R = -f.diff(r, 2) - 4 * f.diff(r) / r + 2 * (1 - f) / r**2
    check("radial_solution", R - 4 * L)
    for eq in (
        B * (f.diff(r) / r + (f - 1) / r**2)
        + f * B.diff(r, 2)
        + (f.diff(r) / 2 + 2 * f / r) * B.diff(r)
        + f * y.diff(r) ** 2 / 2
        + V
        + C / (2 * r**4),
        angular(f, B, B.diff(r), 1),
        f * y.diff(r, 2) + (f.diff(r) + 2 * f / r) * y.diff(r) - R * y / 6 - 4 * a * y**3,
    ):
        numerator = sp.cancel(eq).as_numer_denom()[0]
        check("radial_solution", sp.rem(numerator, H**2 - 6 * M**2 + 3 * C, H))


def real_examples(check, run):
    # Independent chart: static time replaces advanced time. It is valid only
    # off the roots of f. Work directly with rational values.
    t = sp.Symbol("t")
    f = (1 - 1 / r) ** 2 - r**2 / 100
    static = Metric((t, r, z, p), sp.diag(-f, 1 / f, r**2 / (1 - z**2), r**2 * (1 - z**2)))
    records = []
    for slope, cut in zip((sp.S.One, sp.Rational(1, 25)), run.report["slices"], strict=True):
        amplitude = 6 * slope / (1 + 3 * slope**2)
        magnetic = 1 - slope * amplitude
        quartic = -1 / (200 * amplitude**2)
        system = Coupled(
            static,
            (-1 / r, 0, 0, magnetic * z),
            amplitude / (r - 1),
            1 - phi**2 / 6,
            1,
            1,
            sp.Rational(3, 100) + quartic * phi**4,
        )
        for _, eq in system.equations():
            check("independent_static_chart", eq)
        check("real_amplitudes", amplitude**2 - 6 + 3 * (1 + magnetic**2))
        roots = [(5 - sp.sqrt(15), "norm"), (5 + sp.sqrt(15), "norm")]
        zero = 1 + amplitude / sp.sqrt(6)
        if zero > sp.Rational(11, 10):
            roots.insert(1, (zero, "curvature"))
        for event, (root, label) in zip(cut["events"], roots, strict=True):
            lo, hi = map(sp.Rational, event["interval"])
            if not lo <= root <= hi or event["hits"] != [
                {"kind": "zero", "name": label, "order": 1}
            ]:
                raise ArithmeticError("Incorrect isolation of a chart root")
        for segment in cut["segments"]:
            sample = sp.Rational(segment["sample"])
            check("slice_sign", sp.sign(-f.subs(r, sample)) - segment["signs"]["norm"])
            check(
                "slice_sign",
                sp.sign(1 - amplitude**2 / (6 * (sample - 1) ** 2)) - segment["signs"]["curvature"],
            )
        records.append(
            {
                "H": str(amplitude),
                "P": str(magnetic),
                "a4": str(quartic),
                "zero_curvature_coefficient": str(zero),
                "between_horizons": bool(roots[0][0] < zero < roots[-1][0]),
            }
        )
    return records


def calculate():
    counts = {}

    def check(name, expr):
        if sp.cancel(expr) != 0:
            raise ArithmeticError(f"{name}: {sp.factor(expr)}")
        counts[name] = counts.get(name, 0) + 1

    radial_reduction(check)
    all_orders(check)
    radial_solution(check)
    cases = {}
    for name in ("dyon", "melvin", "hair"):
        spec = tomllib.loads((ROOT / f"examples/curved/{name}.toml").read_text())
        cases[name] = curved.experiment(spec)
    field = sp.Symbol("B")
    check(
        "electrovac",
        cases["dyon"].system.metric.matrix[0, 0] + 1 - 2 * M / r + C / (2 * r**2) - L * r**2 / 3,
    )
    check("electrovac", cases["dyon"].system.F2 - 2 * (P**2 - Q**2) / r**4)
    check("electrovac", cases["melvin"].system.F2 - 2 * field**2 / (1 + field**2 * r**2 / 8) ** 4)
    check("electrovac", cases["melvin"].system.ricci_scalar)
    run = cases["hair"]
    check("identification", run.system.metric.matrix[0, 0] + (1 - M / r) ** 2 - L * r**2 / 3)
    check("identification", run.system.scalar - H / (r - M))
    check("identification", run.system.curvature - 1 + phi**2 / 6)
    check("identification", run.system.gauge - 1)
    check("identification", run.system.energy - L - sp.Symbol("a4") * phi**4)
    for relation in (H**2 - 6 * M**2 + 3 * C, 6 * H**2 * sp.Symbol("a4") + L * M**2):
        check("identification", run.solution.divide(relation)[1])
    records = real_examples(check, run)
    return {
        "checks": counts,
        "samples": records,
        "orders_tested": [1, 2, 3, 5, 9],
        "scope": "Local chart identities and pole-order reduction. Stability is not assessed.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--json", type=Path)
    parser.add_argument("--verify-poles", action="store_true")
    args = parser.parse_args()
    result = calculate()
    if args.check:
        if encode(result) != (ROOT / "reports/curved/controls.json").read_text():
            raise SystemExit("Curvature controls differ from the published report")
    else:
        if args.json.suffix != ".json":
            raise SystemExit("Expected a JSON file")
        write_file(args.json, encode(result))
    print("Checks", sum(result["checks"].values()))
    if args.verify_poles:
        from physics_cas.lean import verify

        code = (ROOT / "examples/curved/HigherPole.lean").read_text()
        print("LEAN_VERIFIED ·", verify(code, theorem="Curved.higherPole"))


if __name__ == "__main__":
    main()
