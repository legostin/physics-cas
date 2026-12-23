"""Direct coordinate check of the torus formula at a point, with independent jets."""

from itertools import combinations_with_replacement, product

import sympy as sp

from physics_cas.uplift_system import check


def sym(name, n):
    a = sp.zeros(n)
    for i, j in combinations_with_replacement(range(n), 2):
        a[i, j] = a[j, i] = sp.Symbol(f"{name}_{i}{j}")
    return a


def coordinate_ricci(first, second):
    """Christoffel definition at a Minkowski point. The metric derivatives
    need not vanish. Differentiation of the inverse is included explicitly."""
    size = first[0].rows
    indices = range(size)
    eta = [-1] + [1] * (size - 1)
    gamma = {}
    for k, i, j in product(indices, repeat=3):
        value = (first[i][k, j] + first[j][k, i] - first[k][i, j]) / 2
        gamma[k, i, j] = eta[k] * value

    def deriv(l, k, i, j):
        return eta[k] * (
            (second[l, i][k, j] + second[l, j][k, i] - second[l, k][i, j]) / 2
            - sum(first[l][k, a] * gamma[a, i, j] for a in indices)
        )

    def ric(i, j):
        return sp.expand(
            sum(
                deriv(k, k, i, j)
                - deriv(j, k, i, k)
                + sum(
                    gamma[k, i, j] * gamma[a, k, a] - gamma[k, i, a] * gamma[a, j, k]
                    for a in indices
                )
                for k in indices
            )
        )

    return sp.Matrix(size, size, ric)


def check_dimension(d):
    base = range(4)
    n = 4 + d
    metric = sp.diag(-1, 1, 1, 1)
    first = [sp.zeros(n) for _ in range(n)]
    second = {(i, j): sp.zeros(n) for i in range(n) for j in range(n)}
    dg = [sym(f"g{i}", d) for i in base]
    hess = {(i, j): sym(f"g{min(i, j)}{max(i, j)}", d) for i, j in product(base, repeat=2)}
    da = [sp.Matrix(4, d, lambda a, b, i=i: sp.Symbol(f"u{i}_{a}{b}")) for i in base]
    ds = [sp.trace(a) / 2 for a in dg]
    dds = {(i, j): sp.trace(hess[i, j] - dg[i] * dg[j]) / 2 for i, j in product(base, repeat=2)}
    for i in base:
        first[i][:4, :4] = -metric * ds[i]
        first[i][4:, 4:] = dg[i]
        first[i][:4, 4:] = da[i]
        first[i][4:, :4] = da[i].T
        for j in base:
            sec = second[i, j]
            sec[:4, :4] = metric * (ds[i] * ds[j] - dds[i, j]) + da[i] * da[j].T + da[j] * da[i].T
            sec[4:, 4:] = hess[i, j]
            extra = sp.Matrix(
                4, d, lambda a, b, i=i, j=j: sp.Symbol(f"u{min(i, j)}{max(i, j)}_{a}{b}")
            )
            mixed = da[i] * dg[j] + da[j] * dg[i] + extra
            sec[:4, 4:] = mixed
            sec[4:, :4] = mixed.T
    # Base metric flat here. Second derivatives of a normal-coordinate base
    # enter additively through the ordinary four-dimensional Ricci tensor.
    ric = coordinate_ricci(first, second)
    f = [sp.Matrix(4, 4, lambda i, j, k=k: da[i][j, k] - da[j][i, k]) for k in range(d)]
    box = sum(metric[i, i] * dds[i, i] for i in base)
    stress = sum((a * metric * a.T for a in f), sp.zeros(4))
    target = (
        metric * box / 2
        - stress / 2
        - sp.Matrix(4, 4, lambda i, j: ds[i] * ds[j] / 2 + sp.trace(dg[i] * dg[j]) / 4)
    )
    check(all(sp.expand(v) == 0 for v in (ric[:4, :4] - target)))
    check(sp.expand(sp.trace(ric[4:, 4:]) + box - sp.trace(metric * stress) / 4) == 0)
    variables = set().union(*(m.free_symbols for m in [*first, *second.values()]))
    return {"dimension": d, "jets": len(variables), "horizontal": 10, "vertical_trace": True}
