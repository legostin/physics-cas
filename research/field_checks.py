"""Independent component checks of a first-order source for linearized gravity.

No calls to the search engine's differentiation, coefficient splitter or
elimination routines are used in the controls below.
"""

import argparse
import tomllib
from itertools import combinations_with_replacement, product
from pathlib import Path

import sympy as sp

from physics_cas import field
from physics_cas.lab import encode, write_file

ROOT = Path(__file__).resolve().parents[1]
axes = "txyz"
indices = range(4)
eta = sp.diag(1, -1, -1, -1)


def jet(name, *directions):
    return sp.Symbol(name + "".join("_" + axes[i] for i in sorted(directions)))


def shift(x, i):
    name, *ds = str(x).split("_")
    return jet(name, i, *(axes.index(d) for d in ds))


def change(expr, delta):
    """Differentiate a simultaneous substitution along an affine curve."""
    t = sp.Dummy("direction")
    value = expr.xreplace({x: x + t * delta[x] for x in expr.free_symbols if x in delta})
    return value.diff(t).subs(t, 0)


def D(expr, i):
    return change(
        expr,
        {
            x: shift(x, i)
            for x in expr.free_symbols
            if str(x).split("_")[0] in {"u", "v", "w", *("A" + a for a in axes)}
            or str(x).startswith("h")
        },
    )


def vector(entries):
    return sp.Matrix(list(entries))


def divergence(T, j):
    return sum(eta[i, i] * D(T[i, j], i) for i in indices)


def linearized_gravity(run, check):
    def h(i, j, *ds):
        return jet("h" + axes[min(i, j)] + axes[max(i, j)], *ds)

    # R^(1)_ij and G^(1)_ij from the flat-space Ricci variation.
    Ric = sp.zeros(4)
    for i, j, k in product(indices, repeat=3):
        Ric[i, j] += eta[k, k] * (h(k, j, k, i) + h(k, i, k, j) - h(i, j, k, k) - h(k, k, i, j)) / 2
    G = Ric - eta * sp.trace(eta * Ric) / 2
    for E, (i, j) in zip(run.equations, combinations_with_replacement(indices, 2), strict=True):
        check("linearized_einstein", E - (2 if i == j else 4) * eta[i, i] * eta[j, j] * G[i, j])
    for j in indices:
        check("bianchi", divergence(G, j))
    return G


def source(run, G, check):
    e, k, m, n, u, v, w = sp.symbols("e k m n u v w")
    A = vector(jet("A" + a) for a in axes)
    X = u**2 + v**2
    U = vector(jet("u", i) for i in indices) + e * A * v
    V = vector(jet("v", i) for i in indices) - e * A * u
    W = vector(jet("w", i) for i in indices)
    F = sp.Matrix(4, 4, lambda i, j: shift(A[j], i) - shift(A[i], j))
    current = e * eta * (v * U - u * V)
    EM = vector(eta[i, i] * divergence(F, i) for i in indices) + current
    eu = -sum(eta[i, i] * (D(U[i], i) + e * A[i] * V[i]) for i in indices) - (m**2 + k * w**2) * u
    ev = -sum(eta[i, i] * (D(V[i], i) - e * A[i] * U[i]) for i in indices) - (m**2 + k * w**2) * v
    ew = -sum(eta[i, i] * D(W[i], i) for i in indices) - (n**2 + k * X) * w
    equations = [*EM, eu, ev, ew]
    for a, b in zip(equations, run.equations, strict=True):
        check("matter_equations", a - b)
    # Covariant components of the nine candidate tensors.
    tensors = [
        -F * eta * F.T,
        eta * sp.trace(eta * F * eta * F.T),
        U * U.T + V * V.T,
        eta * (U.dot(eta * U) + V.dot(eta * V)),
        eta * X,
        W * W.T,
        eta * W.dot(eta * W),
        eta * w**2,
        eta * X * w**2,
    ]
    TF = tensors[0] + tensors[1] / 4
    TC = tensors[2] - tensors[3] / 2 + m**2 * tensors[4] / 2
    TN = tensors[5] - tensors[6] / 2 + n**2 * tensors[7] / 2
    interaction = k * tensors[8] / 2
    T = TF + TC + TN + interaction
    (balance,) = run.balances
    chi = sp.Symbol("chi")
    delta = {u: -e * v * chi, v: e * u * chi}
    for i in indices:
        delta[A[i]] = shift(chi, i)
        delta[jet("u", i)] = -e * (jet("v", i) * chi + v * shift(chi, i))
        delta[jet("v", i)] = e * (jet("u", i) * chi + u * shift(chi, i))
        for j in indices:
            delta[shift(A[i], j)] = jet("chi", i, j)
    for i, j in product(indices, repeat=2):
        check("tensor_identification", balance.currents[j][i] - 4 * eta[i, i] * T[i, j])
        check("gauge_invariance", change(T[i, j], delta))

    # Check each transfer separately, before applying any equations of motion.
    coupling = sp.Symbol("alpha")
    for j in indices:
        lorentz = F.row(j).dot(current)
        vector_residual = F.row(j).dot(EM)
        scalar_residual = eu * U[j] + ev * V[j]
        contact_c = k * w**2 * D(X, j) / 2
        contact_n = k * X * w * W[j]
        check("maxwell_transfer", divergence(TF, j) - lorentz + vector_residual)
        check("doublet_transfer", divergence(TC, j) + lorentz + contact_c + scalar_residual)
        check("singlet_transfer", divergence(TN, j) + contact_n + ew * W[j])
        check("contact_transfer", divergence(interaction, j) - contact_c - contact_n)
        check(
            "source_consistency",
            divergence(G - coupling * T, j)
            - coupling * (vector_residual + scalar_residual + ew * W[j]),
        )

    # Rebuild the eight decisive rows: solve for mixed partials independently,
    # then read the selected monomials via SymPy's polynomial representation.
    pivots = (
        [jet("At", 0, j) for j in (1, 2, 3)] + [jet("At", 1, 1)] + [jet(a, 0, 0) for a in "uvw"]
    )
    (solution,) = sp.solve(equations, pivots, dict=True, simplify=False)
    for eq in equations:
        check("shell_substitution", eq.xreplace(solution))
    variables = [
        jet(name, *key)
        for name in ("At", "Ax", "Ay", "Az", "u", "v", "w")
        for order in range(3)
        for key in combinations_with_replacement(indices, order)
    ]
    rows = []
    for j, monomial in run.witness.rows:
        row = []
        for tensor in tensors:
            residual = divergence(tensor, j).xreplace(solution)
            row.append(sp.Poly(residual, *variables, domain="EX").coeff_monomial(monomial))
        rows.append(row)
    M = sp.Matrix(rows)
    for value in M - run.witness.matrix:
        check("coefficient_entries", value)
    det = sp.factor(M[:, run.witness.pivots].det(method="berkowitz"))
    if det == 0 or sp.expand(det - run.witness.determinant) != 0:
        raise ArithmeticError("Incorrect rank witness")
    return det


def calculate():
    counts = {}

    def check(name, value):
        if sp.expand(value) != 0:
            raise ArithmeticError(f"{name}: {sp.expand(value)}")
        counts[name] = counts.get(name, 0) + 1

    def load(name):
        data = tomllib.loads((ROOT / f"examples/field/{name}.toml").read_text())
        return field.experiment(data)

    G = linearized_gravity(load("spin2"), check)
    run = load("matter")
    det = source(run, G, check)
    strata = []
    for case in (run, *run.cases):
        s = case.report["search"]
        strata.append(
            {
                "fixed": case.report["input"].get("fixed", {}),
                "rank": s["rank"],
                "dimension": len(s["basis"]),
                "minor": s["witness"]["determinant"],
            }
        )
    return {
        "checks": counts,
        "source_minor": str(det),
        "strata": strata,
        "scope": "Local polynomial identities for matter on a flat background and a linear spin-two source. No gravitational backreaction.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--json", type=Path)
    args = parser.parse_args()
    result = calculate()
    if args.check:
        if encode(result) != (ROOT / "reports/field/coupling.json").read_text():
            raise SystemExit("Control calculation differs from the published report")
    else:
        if args.json.suffix != ".json":
            raise SystemExit("Expected a JSON file")
        write_file(args.json, encode(result))
    print("Checks", sum(result["checks"].values()), "· determinant", result["source_minor"])


if __name__ == "__main__":
    main()
