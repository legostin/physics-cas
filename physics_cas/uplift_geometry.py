"""Independent five-coordinate check. No reduced Einstein or gauge rows are used."""

from itertools import combinations, permutations

import sympy as sp

from .geometry import Metric
from .uplift_system import check

v, r, z, p, y, M = sp.symbols("v r z p y M")
axes = (v, r, z, p, y)
pairs = tuple(combinations(range(5), 2))
quads = tuple(combinations(range(5), 4))


def sign(indices):
    return (-1) ** sum(a > b for i, a in enumerate(indices) for b in indices[i + 1 :])


def d_star(f, inv):
    raised = (inv * f * inv).applyfunc(sp.cancel)
    star = {}
    for i, j in pairs:
        ii = tuple(k for k in range(5) if k not in (i, j))
        star[ii] = sign((i, j, *ii)) * r**2 * raised[i, j]
    return [
        sp.cancel(
            sum((-1) ** i * star[h[:i] + h[i + 1 :]].diff(axes[idx]) for i, idx in enumerate(h))
        )
        for h in quads
    ]


def wedge(f, h):
    return [
        sum(
            sign(idx) * f[idx[0], idx[1]] * h[idx[2], idx[3]]
            for idx in permutations(quad)
            if idx[0] < idx[1] and idx[2] < idx[3]
        )
        for quad in quads
    ]


def charts(n):
    """Basis potentials for F_i, *F_i with symbolic electric and magnetic charges."""
    charges = sp.symbols(" ".join(f"E{i + 1} P{i + 1}" for i in range(n)))
    u = []
    for e, b in zip(charges[::2], charges[1::2], strict=True):
        u.extend((sp.Matrix([-e / r, 0, 0, b * z, 0]), sp.Matrix([b / r, 0, 0, e * z, 0])))
    return charges, sp.Matrix.hstack(*u)


def build(reduction, point=None):
    charges, potentials = charts(reduction.n)
    if point is not None:
        potentials = potentials.subs(dict(zip(charges, point, strict=True)))
        charges = point
    f = 1 - 2 * M / r + sum(q * q for q in charges) / r**2
    base = sp.diag(-f, 0, r**2 / (1 - z**2), r**2 * (1 - z**2), 0)
    base[0, 1] = base[1, 0] = 1
    one = potentials * sp.Matrix(reduction.twist) + sp.eye(5)[:, 4]
    metric = Metric(axes, base + one * one.T)
    check(sp.cancel(metric.matrix.det(method="domain-ge") + r**4) == 0)
    forms = []
    for row in reduction.basis:
        grad = (potentials * sp.Matrix(row)).jacobian(axes)
        forms.append(grad.T - grad)
    return metric, forms


def compact(entries):
    out = {}
    for key, item in entries:
        val = sp.cancel(item)
        if val != 0:
            out[key] = str(sp.factor(val))
    return out


def gauge(forms, inv, g, c):
    maxwell = [d_star(f, inv) for f in forms]
    wedges = {(i, j): wedge(a, b) for i, a in enumerate(forms) for j, b in enumerate(forms)}

    def residual(i, k):
        return sum(g[i, j] * x[k] for j, x in enumerate(maxwell)) + sum(
            c.get(tuple(sorted((i, j, l))), 0) * w[k] for (j, l), w in wedges.items()
        )

    return compact(
        (f"H{i + 1}_" + "".join(str(axes[j]) for j in ii), residual(i, k))
        for i in range(len(forms))
        for k, ii in enumerate(quads)
    )


def verify_chart(reduction, answer, counter=None, point=None):
    metric, forms = build(reduction, point)
    results = []
    for param in [answer] + ([] if counter is None else [counter]):
        kinetic, c = reduction.split(param)
        stress = sp.zeros(5)
        for i, a in enumerate(forms):
            for j, b in enumerate(forms):
                if kinetic[i, j]:
                    stress += kinetic[i, j] * (a * metric.inverse * b.T)
        norm = sp.cancel(sp.trace(metric.inverse * stress))
        equations = metric.ricci - stress / 2 + norm * metric.matrix / 12
        check(equations == equations.T)
        result = compact(
            (f"R_{axes[i]}{axes[j]}", equations[i, j]) for i in range(5) for j in range(i, 5)
        )
        result.update(gauge(forms, metric.inverse, kinetic, c))
        results.append(result)
    check(not results[0], "Не пройдена прямая проверка в пяти измерениях")
    return {
        "independent_components": 15 + 5 * len(forms),
        "domain": "r > 0, -1 < z < 1, local gauge patch",
        "charges": "symbolic" if point is None else list(map(str, point)),
        "residuals": results[0],
        **({"competitor": results[1]} if counter is not None else {}),
    }
