"""Fit a scalar density and its partial derivatives on rational parametric paths."""

from dataclasses import dataclass
from itertools import combinations_with_replacement as multisets
from math import comb

import sympy as sp

from .expressions import Expressions, symbols
from .uplift_system import Equation, contradiction, dot, linear, matrix, rank


def check(ok, msg="Проверьте входные данные extend"):
    if not ok:
        raise ValueError(msg)


@dataclass(frozen=True)
class Path:
    at: tuple
    data: tuple
    guards: tuple


@dataclass(frozen=True)
class Fit:
    variables: tuple
    parameter: sp.Symbol
    paths: tuple
    terms: tuple
    rows: tuple
    particular: tuple | None
    kernel: tuple

    def on(self, path, expr, wrt=()):
        return sp.cancel(
            partial(expr, wrt).xreplace(dict(zip(self.variables, path.at, strict=True)))
        )

    def density(self, v):
        return dot(self.terms, v)


def partial(expr, wrt):
    return expr.diff(*wrt) if wrt else expr


def parse(spec):
    check(
        isinstance(spec, dict)
        and {"variables", "parameter", "degree", "paths"}
        <= set(spec)
        <= {"variables", "parameter", "degree", "paths", "even"}
    )
    xs = symbols(spec["variables"])
    (t,) = symbols([spec["parameter"]])
    degree = spec["degree"]
    check(
        1 <= len(xs) <= 6
        and t not in xs
        and type(degree) is int
        and 0 <= degree <= 12
        and comb(degree + len(xs), degree) <= 210
    )
    even = set(symbols(spec.get("even", [])))
    check(even <= set(xs))
    terms = tuple(
        sp.prod(indices, start=sp.S.One)
        for k in range(degree + 1)
        for indices in multisets(xs, k)
        if all(indices.count(x) % 2 == 0 for x in even)
    )
    raw = spec["paths"]
    check(isinstance(raw, list) and 1 <= len(raw) <= 16)
    paths = []
    for item in raw:
        check(isinstance(item, dict) and set(item) == {"at", "data"})
        env = Expressions((t,))
        at = env.vector(item["at"], len(xs))
        check(isinstance(item["data"], list) and 1 <= len(item["data"]) <= 32)
        data = []
        for entry in item["data"]:
            check(
                isinstance(entry, list)
                and 1 <= len(entry) <= 13
                and all(isinstance(v, str) for v in entry)
            )
            wrt = tuple(map(sp.Symbol, entry[1:]))
            check(set(wrt) <= set(xs))
            data.append((wrt, env.parse(entry[0])))
        guards = set()
        for condition in env.nonzero:
            num, den = sp.together(condition).as_numer_denom()
            check(sp.expand(num) != 0, "Тождественно нулевой знаменатель")
            for factor in (num, den):
                guards.update(p for p, _ in sp.factor_list(factor)[1])
        paths.append(Path(tuple(at), tuple(data), tuple(sorted(guards, key=str))))
    return xs, t, terms, tuple(paths)


def coefficients(expressions, t):
    """Clear a common denominator for one scalar equality, preserving all powers."""
    parts = [sp.cancel(e).as_numer_denom() for e in expressions]
    den = sp.lcm([d for _, d in parts])
    polys = [sp.Poly(n * sp.cancel(den / d), t, domain=sp.QQ) for n, d in parts]
    powers = sorted({p[0] for poly in polys for p in poly.monoms() if not poly.is_zero})
    return [(p, tuple(poly.nth(p) for poly in polys)) for p in powers]


def fit(spec):
    xs, t, terms, paths = parse(spec)
    rows = []
    for i, path in enumerate(paths):
        point = dict(zip(xs, path.at, strict=True))
        for j, (wrt, target) in enumerate(path.data):
            values = [partial(term, wrt).xreplace(point) for term in terms]
            for p, row in coefficients([*values, target], t):
                rows.append(Equation(f"{i}.{j}.{p}", row[:-1], row[-1]))
    if not rows:
        rows.append(Equation("zero", (sp.S.Zero,) * len(terms), sp.S.Zero))
    v, free = linear(rows)
    run = Fit(xs, t, paths, terms, tuple(rows), v, tuple(free or ()))
    if v is not None:
        for path in paths:
            for wrt, target in path.data:
                check(sp.cancel(run.on(path, run.density(v), wrt) - target) == 0)
                check(all(run.on(path, run.density(h), wrt) == 0 for h in run.kernel))
    return run


def probes(run):
    """Choose a minimal set of scalar derivative evaluations separating all free directions.

    Grow the row space one order at a time. Evaluate a nonzero projected
    rational function at a regular positive integer where it is nonzero.
    """
    if not run.kernel:
        return []
    base = run.density(run.particular)
    modes = [run.density(k) for k in run.kernel]
    size = len(modes)
    t = run.parameter
    chosen = []
    # Columns span the current invisible subspace in the original kernel coordinates.
    residual = sp.eye(size)
    degree = max(sp.Poly(v, *run.variables).total_degree() for v in modes)
    for order in range(degree + 1):
        for i, path in enumerate(run.paths):
            for wrt in multisets(run.variables, order):
                response = sp.Matrix([[run.on(path, m, wrt) for m in modes]])
                while True:
                    projected = (response * residual).applyfunc(sp.cancel)
                    witness = next((v for v in projected if v != 0), None)
                    if witness is None:
                        break
                    # Avoid removable input poles, including ones lost during cancellation.
                    guards = path.guards
                    n = 1
                    while any(g.subs(t, n) == 0 for g in guards) or witness.subs(t, n) == 0:
                        n += 1
                    row = response.subs(t, n)
                    kernel = (row * residual).nullspace()
                    chosen.append(
                        {
                            "path": i,
                            "parameter": str(n),
                            "wrt": list(map(str, wrt)),
                            "base": str(run.on(path, base, wrt).subs(t, n)),
                            "weights": list(map(str, row)),
                        }
                    )
                    if not kernel:
                        check(len(chosen) == size)
                        return chosen
                    residual = residual * sp.Matrix.hstack(*kernel)
    raise ArithmeticError("Невозможно различить ненулевой полином всеми производными")


def describe(run):
    status = "excluded" if run.particular is None else "family" if run.kernel else "unique"
    data = {
        "status": status,
        "terms": list(map(str, run.terms)),
        "rank": rank(run.rows),
        "equations": len(run.rows),
        "nonzero": [list(map(str, p.guards)) for p in run.paths],
    }
    if run.particular is None:
        w = contradiction(run.rows)
        data["conflict"] = {run.rows[int(i)].kind: v for i, v in w.items()}
        return data
    base = run.density(run.particular)
    degree = 0 if base == 0 else int(sp.Poly(base, *run.variables).total_degree())
    # Columns ordered by degree. The first prefix spanning the RHS is minimal.
    if degree:
        before = [
            i for i, u in enumerate(run.terms) if sp.Poly(u, *run.variables).total_degree() < degree
        ]
        mat = matrix(run.rows)
        check(mat[:, before].rank() < mat[:, [*before, -1]].rank())
    data.update(
        particular=str(base),
        minimum_degree=degree,
        kernel=[str(sp.factor(run.density(v))) for v in run.kernel],
        probes=probes(run),
    )
    return data
