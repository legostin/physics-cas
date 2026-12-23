"""From a rational lapse family, or calibrated radial profiles, to a common Hamiltonian."""

from dataclasses import dataclass
from itertools import combinations_with_replacement
from math import comb

import sympy as sp

from .causality_symbol import check, strings
from .expressions import Expressions, symbols
from .extend_polynomial import coefficients
from .uplift_system import (
    Equation,
    contradiction,
    dot,
    linear,
    matrix,
    rank,
    vector,
)

r, mass = sp.symbols("r M")


def variables(m):
    check(type(m) is int and 1 <= m <= 4)
    return sp.symbols(f"d1:{m + 1} b1:{m + 1}")


def charges(m):
    return sp.symbols(f"q1:{m + 1} g1:{m + 1}")


def source(f):
    return sp.cancel(2 * (1 - f - r * f.diff(r)) / r**2)


def guards(lang):
    return sorted(str(sp.factor(z)) for z in lang.nonzero)


def excluded_loci(xs, spec):
    """Detect when an original denominator vanishes on an entire flux state."""
    if "train" in spec:
        return ()
    qs = charges(len(xs) // 2)
    if "lapse" in spec:
        parser = Expressions((r, mass, *qs))
        parser.vector(spec["lapse"])
    else:
        parser = Expressions(xs)
        parser.vector(spec["energy"])
        parser.vector(spec.get("add_sqrt", []))
    scaled = dict(zip(qs, (x * r**2 for x in xs), strict=True))
    result = []
    for entry in parser.nonzero:
        num = sp.cancel(entry.xreplace(scaled)).as_numer_denom()[0]
        guard = sum(v**2 for v in sp.Poly(num, mass, r).coeffs())
        check(guard != 0, "Тождественно нулевой знаменатель")
        if guard.free_symbols:
            result.append(guard)
    return tuple(sorted(result, key=str))


def family(xs, raw):
    qs = charges(len(xs) // 2)
    parser = Expressions((r, mass, *qs))
    f = sum(parser.vector(raw), sp.S.Zero)
    check(f != 0)
    # Hold both physical flux densities and matter couplings fixed.
    scaled = dict(zip(qs, (x * r**2 for x in xs), strict=True))
    h = sp.cancel(source(f).xreplace(scaled))
    defects = {str(t): str(sp.factor(h.diff(t))) for t in (mass, r) if h.has(t)}
    data = {"nonzero": guards(parser), "normalized": str(sp.factor(h))}
    if defects:
        return None, data | {"status": "incompatible", "defects": defects}
    check(
        sp.cancel(h.xreplace(dict(zip(xs, (q / r**2 for q in qs), strict=True))) - source(f)) == 0
    )
    return h, data | {"status": "common"}


def rows(table, n):
    check(isinstance(table, dict) and 1 <= len(table) <= 256)
    symbols(list(table))
    for key in sorted(table):
        row = table[key]
        check(isinstance(row, dict) and set(row) == {"charges", "lapse"})
        q = vector(row["charges"], n)
        parser = Expressions((r,))
        f = parser.parse(row["lapse"])
        check(f != 0 and any(q))
        yield key, q, f, guards(parser)


def features(xs, degree, kind):
    check(type(degree) is int and degree in (2, 4, 6, 8, 10, 12))
    check(kind in ("even", "norms"))
    n = len(xs) // 2
    generators = xs if kind == "even" else tuple(xs[i] ** 2 + xs[n + i] ** 2 for i in range(n))
    step = 1 if kind == "even" else 2
    top = degree // step
    check(comb(len(generators) + top - 1, top) <= 100, "Слишком много старших мономов")
    return tuple(
        (k * step, sp.prod(t, start=sp.S.One))
        for k in range(top + 1)
        if (k * step) % 2 == 0
        for t in combinations_with_replacement(generators, k)
    )


@dataclass(frozen=True)
class Fit:
    xs: tuple
    features: tuple
    equations: tuple
    particular: tuple | None
    kernel: tuple

    def law(self, vec):
        return dot([t for _, t in self.features], vec)


def fit(xs, spec):
    terms = features(xs, spec["degree"], spec["basis"])
    deg = sorted({d for d, _ in terms})
    eq = []
    holes = {}
    for key, q, f, guard in rows(spec["train"], len(xs)):
        holes[key] = guard
        point = dict(zip(xs, q, strict=True))
        val = [g.xreplace(point) for _, g in terms]
        # Clear the denominators once per radial degree.
        for power, row in coefficients([*(r ** (-2 * t) for t in deg), source(f)], r):
            weights = dict(zip(deg, row[:-1], strict=True))
            line = tuple(x * weights[d] for (d, _), x in zip(terms, val, strict=True))
            eq.append(Equation(f"{key}.{power}", line, row[-1]))
    particular, kernel = linear(eq)
    return Fit(xs, terms, tuple(eq), particular, tuple(kernel or ())), holes


def plan(run):
    """One new full profile resolves one degree of freedom in the top block."""
    top = run.features[-1][0]
    idx = [i for i, (d, _) in enumerate(run.features) if d == top]
    K = matrix(run.equations)[:, idx].nullspace()
    if not K:
        check(not run.kernel)
        return []
    basis = sp.Matrix.hstack(*K)
    row = sp.Matrix([[run.features[i][1] for i in idx]])
    chosen = []
    while basis.cols:
        term = (row * basis[:, 0])[0].expand()
        check(term != 0)
        at = {}
        for x in run.xs:
            for v in range(top + 1):
                value = sp.expand(term.subs(x, v))
                if value != 0:
                    term = value
                    at[x] = sp.Integer(v)
                    break
            check(x in at)
        chosen.append(strings(at.values()))
        rest = (row.xreplace(at) * basis).nullspace()
        if not rest:
            break
        basis = basis * sp.Matrix.hstack(*rest)
    check(len(chosen) == len(K))
    return chosen


def infer(xs, spec):
    run, holes = fit(xs, spec)
    report = {
        "basis": spec["basis"],
        "degree": spec["degree"],
        "terms": [str(t) for _, t in run.features],
        "rank": rank(run.equations),
        "nonzero": holes,
    }
    if run.particular is None:
        bad = contradiction(run.equations)
        return None, report | {
            "status": "excluded",
            "conflict": {run.equations[int(i)].kind: w for i, w in bad.items()},
        }
    h = run.law(run.particular)
    for _, q, f, _ in rows(spec["train"], len(xs)):
        check(residual(h, xs, q, f) == 0)
    if run.kernel:
        return None, report | {
            "status": "family",
            "particular": str(h),
            "kernel": [str(run.law(v)) for v in run.kernel],
            "next_charges": plan(run),
        }
    # Integrate the polynomial energy term by term, leaving the mass free.
    qs = charges(len(xs) // 2)
    f = lapse(run, qs, mass)
    check(residual(h, xs, qs, f) == 0)
    return h, report | {
        "status": "common",
        "coefficients": strings(run.particular),
        "lapse": str(sp.expand(f)),
    }


def residual(h, xs, q, f):
    at = dict(zip(xs, (v / r**2 for v in q), strict=True))
    num, den = h.as_numer_denom()
    check(sp.cancel(den.xreplace(at)) != 0, "Профиль целиком лежит на полюсе закона")
    return sp.factor(sp.cancel(num.xreplace(at) / den.xreplace(at) - source(f)))


def compare(h, xs, tests, domain=()):
    answer = {}
    for key, q, f, guard in rows(tests, len(xs)):
        at = dict(zip(xs, (v / r**2 for v in q), strict=True))
        check(
            all(sp.cancel(g.xreplace(at)) != 0 for g in domain), "Выбранный луч вне области закона"
        )
        delta = residual(h, xs, q, f)
        answer[key] = {
            "status": "matches" if delta == 0 else "different",
            "residual": str(delta),
            "nonzero": guard,
        }
    return answer


def lapse(run, qs, mass):
    xs = run.xs
    point = dict(zip(xs, qs, strict=True))
    f = (
        1
        - 2 * mass / r
        + sum(
            k * t.xreplace(point) * r ** (2 - 2 * d) / (2 * (2 * d - 3))
            for (d, t), k in zip(run.features, run.particular, strict=True)
        )
    )
    return f
