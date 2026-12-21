"""Identify the discovered integrals only after the parameter search.

The vector formulas below are independent controls, not input to the search.
"""

import argparse
import tomllib
from itertools import product
from pathlib import Path

import sympy as sp

from physics_cas import lab
from physics_cas.variational import Action

ROOT = Path(__file__).resolve().parents[1]


def experiment(name):
    return lab.experiment(tomllib.loads((ROOT / f"examples/action/{name}.toml").read_text()))


def calculate():
    family = experiment("monopole")
    chart = experiment("monopole_chart")
    (special,) = family.branches
    state = family.flow.state
    q = sp.Matrix(state.variables[:3])
    v = sp.Matrix(state.variables[3:])
    x, y, z = q
    vx, vy, _ = v
    r = sp.sqrt(state.radius2)
    g, mu, h = sp.symbols("g mu h")
    H = v.dot(v) / 2 - mu / r + h / (2 * r**2)
    J = q.cross(v) - g * q / r
    A = v.cross(J) - mu * q / r
    tuned = {h: g**2}
    counts = {}

    def check(name, expressions):
        for e in expressions:
            if not state.zero(e):
                raise ArithmeticError(f"{name}: {state.compact(e)}")
            counts[name] = counts.get(name, 0) + 1

    check(
        "chart_flow",
        [a - b for a, b in zip(family.flow.rates, chart.action.flow.rates, strict=True)],
    )
    check(
        "specialization",
        [a.xreplace(tuned) - b for a, b in zip(family.flow.rates, special.flow.rates, strict=True)],
    )
    check("energy", [chart.action.energy - H])
    check(
        "noether_rotations",
        [a - b for a, b in zip(chart.integrals[1:], (J[2], J[0], J[1]), strict=True)],
    )
    # An independent potential on the other chart. The difference is
    # closed locally. This check makes no claim about a global primitive.
    south = Action(
        state, v.dot(v) / 2 + mu / r - h / (2 * r**2) - g * (x * vy - y * vx) / (r * (r - z))
    )
    check("south_flow", [a - b for a, b in zip(family.flow.rates, south.flow.rates, strict=True)])
    if not Action(state, chart.action.lagrangian - south.lagrangian).is_null():
        raise ArithmeticError("The two chart actions fail to agree on their overlap")
    check("angular_momentum", [family.flow.derivative(e) for e in J])
    obstruction = (h - g**2) * q.cross(J) / r**4
    check(
        "hidden_derivative",
        [family.flow.derivative(e) - b for e, b in zip(A, obstruction, strict=True)],
    )
    check("hidden_conservation", [special.flow.derivative(e) for e in A])
    E = H.xreplace(tuned)
    check("relations", [J.dot(A) - mu * g, A.dot(A) - 2 * E * (J.dot(J) - g**2) - mu**2])

    # Independent gauge-free bracket, with {v_i, v_j}=g ε_ijk q_k/r³.
    def bracket(f, k):
        fq, fv = [sp.Matrix([sp.diff(f, c) for c in coordinates]) for coordinates in (q, v)]
        kq, kv = [sp.Matrix([sp.diff(k, c) for c in coordinates]) for coordinates in (q, v)]
        return fq.dot(kv) - fv.dot(kq) + g * q.dot(fv.cross(kv)) / r**3

    for i, j in product(range(3), repeat=2):
        coeff = sp.Matrix([sp.LeviCivita(i, j, k) for k in range(3)])
        check(
            "poisson",
            [
                bracket(J[i], J[j]) - coeff.dot(J),
                bracket(J[i], A[j]) - coeff.dot(A),
                bracket(A[i], A[j]) + 2 * E * coeff.dot(J),
            ],
        )
    # Derive the change of basis by coefficient comparison over Q(g,mu).
    canonical = [E, *J, *A]
    cs = sp.symbols("c0:7")
    changes = []
    for found in special.integrals:
        M, b = state.matrix(
            [sum(c * f for c, f in zip(cs, canonical)) - found], cs, radial_first=True
        )
        solution, free = M.gauss_jordan_solve(b)
        if free.rows:
            raise ArithmeticError("Ambiguous basis change")
        check("basis_identity", [found - sum(c * f for c, f in zip(solution, canonical))])
        changes.append(list(solution))
    det = sp.factor(sp.Matrix(changes).det())
    if det == 0:
        raise ArithmeticError("The two bases are inequivalent")
    return {
        "canonical_basis": ["E", "Jx", "Jy", "Jz", "Ax", "Ay", "Az"],
        "discovered_rows": [list(map(str, row)) for row in changes],
        "determinant": str(det),
        "identities_checked": counts,
        "overlap": "Euler operator of the difference vanishes on r > 0, x² + y² > 0",
        "scope": "Symbolic checks. The change of basis requires a nonzero determinant.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--json", type=Path)
    args = parser.parse_args()
    report = calculate()
    text = lab.encode(report)
    if args.check:
        if text != (ROOT / "reports/action/identification.json").read_text():
            raise SystemExit("Identification differs from the published report")
    else:
        if args.json.suffix != ".json":
            parser.error("Expected a JSON file")
        lab.write_file(args.json, text)
    print("Symbolic identities", sum(report["identities_checked"].values()))
    print("Basis determinant", report["determinant"])


if __name__ == "__main__":
    main()
