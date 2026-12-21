"""Explicit perturbations of two scalar-free metrics and checks of design decisions."""

import argparse
from collections import Counter
from dataclasses import replace
from itertools import combinations
from pathlib import Path

import sympy as sp

from physics_cas import compare, curved
from physics_cas.lab import encode, write_file

ROOT = Path(__file__).resolve().parents[1]
MODELS = ROOT / "examples/compare"


def expansion(data, dimension, check):
    # Differentiate the complete residuals with a concrete displacement,
    # without calling the jet-order formulas or the linear_mass routine.
    model = curved.experiment(data["models"]["rn"]).system
    v, r, angle, p, *rest = model.axes
    eps = sp.Symbol("eps")
    psi = 1 + v + angle * r + p + sum(rest)
    sys = replace(model, scalar=eps * psi)
    volume = r ** (dimension - 2) / (2 if dimension == 5 else 1)
    grad = sys.metric.inverse * sp.Matrix([psi.diff(x) for x in sys.axes])
    box = sum((volume * u).diff(x) for u, x in zip(grad, sys.axes)) / volume
    mu, xi, alpha, L = sp.symbols("mu xi alpha L")
    F2, R = sys.F2, sys.ricci_scalar
    check(
        "trace",
        2 * (dimension - 2) * R - 4 * dimension * L - (dimension - 4) * F2,
    )
    effective = mu + xi * R + alpha * F2 / 2
    terms = {"metric": [], "maxwell": [], "scalar": []}
    for label, residual in sys.equations():
        sector = label.split("(")[0]
        polynomial = sp.Poly(residual, eps)
        check("background", polynomial.nth(0))
        target = box - effective * psi if sector == "scalar" else 0
        check("first_variation", polynomial.nth(1) - target)
        if not polynomial.is_zero:
            terms[sector].append(dict(polynomial.terms()))
    return terms


def check_orders(data, report, terms, check):
    at = compare.constants(data["at"])
    for setting in data["setting"]:
        shared = compare.constants(setting["parameters"]) | at
        predictions = {
            row["name"]: compare.constants(row["parameters"]) | shared for row in data["candidate"]
        }
        for case in report["settings"][setting["name"]]["residual_orders"]:
            a, b = map(predictions.get, case["pair"])
            for sector, equations in terms.items():
                orders = [
                    power
                    for equation in equations
                    for (power,), coeff in equation.items()
                    if sp.cancel(coeff.xreplace(a) - coeff.xreplace(b)) != 0
                ]
                actual = min(orders, default=None)
                if actual != case["orders"][sector]:
                    raise ArithmeticError((setting["name"], case, sector, actual))
                check("perturbed_residual_orders", 0)


def check_plan(run, check):
    # Exhaust all combinations up to the reported size on these small cases.
    masks = []
    for setting in run.report["settings"].values():
        for cell in setting["accessible_cells"]:
            for pairs in cell["separated"].values():
                masks.append(frozenset(map(tuple, pairs)))
    total = frozenset().union(*masks)
    for n in range(len(run.plan)):
        if any(frozenset().union(*x) == total for x in combinations(masks, n)):
            raise ArithmeticError("A shorter design exists")
        check("lower_bound", 0)
    if set().union(*(w.choice.pairs for w in run.plan)) != total:
        raise ArithmeticError("Not all distinguishable pairs were covered")
    check("coverage", 0)
    x = run.axis
    for w in run.plan:
        lo, hi = w.interval
        # Sturm counts and endpoint signs are independent of the Bernstein test.
        for poly in w.polynomials:
            p = sp.Poly(poly, x, domain=sp.QQ)
            if p.eval(lo) <= 0 or p.eval(hi) <= 0 or p.count_roots(lo, hi):
                raise ArithmeticError("A claimed strict bound fails")
            check("root_counts", 0)


def calculate():
    counts = Counter()

    def check(name, difference):
        if sp.cancel(difference) != 0:
            raise ArithmeticError(f"{name} failed: {difference}")
        counts[name] += 1

    for name, dimension in (("response", 4), ("dimension", 5), ("hair", 4)):
        data = compare.load(MODELS / f"{name}.toml")
        run = compare.experiment(data)
        check_plan(run, check)
        if name != "hair":
            check_orders(data, run.report, expansion(data, dimension, check), check)
    transitions = {}
    data = compare.load(MODELS / "response.toml")
    for error, expected in (("1/40", 1), ("3/100", 2), ("1/20", 2), ("3/50", 1), ("1/10", 0)):
        data["probes"]["mass2"] = error
        run = compare.experiment(data)
        check("noise_sweep", len(run.plan) - expected)
        transitions[error] = {
            "readings": len(run.plan),
            "unseparated": len(run.report["unseparated"]),
        }
    return {
        "checks": dict(counts),
        "error_sweep": transitions,
        "scope": "Fixed-background equation residuals with a test displacement. No nonlinear solution, instability or direct astrophysical measurement is implied.",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--json", type=Path)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--verify-trace", action="store_true")
    args = parser.parse_args()
    report = calculate()
    if args.check and encode(report) != (ROOT / "reports/compare/controls.json").read_text():
        raise RuntimeError("Control report mismatch")
    if args.verify_trace:
        from physics_cas.lean import verify

        print(verify((MODELS / "Trace.lean").read_text(), theorem="Response.identifiable"))
    if args.json:
        write_file(args.json, encode(report))
    print("Checks", sum(report["checks"].values()))


if __name__ == "__main__":
    main()
