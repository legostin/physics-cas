"""Outer bounds on real coefficients with shared, bounded errors in both sides.

Each measured quantity introduces ONE normalized error in [-1,1]. The same
variable may occur on either side, in different rows or multiple times.
"""

from dataclasses import dataclass
from fractions import Fraction as Q

import sympy as sp
from sympy.solvers.solveset import NonlinearError

from .bridge_models import num
from .drive_fit import best, old
from .drive_models import check, encode
from .expressions import Expressions, symbols

SCALE = 10**9


def floor(x):
    return sp.Rational(int(sp.floor(x * SCALE)), SCALE)


def ceil(x):
    return -floor(-x)


def nearest(x):
    return floor(x + sp.Rational(1, 2 * SCALE))


def abs_mat(m):
    return m.applyfunc(abs)


def strings(v):
    return list(map(str, v))


def interval(mid, radius):
    return [str(floor(mid - radius)), str(ceil(mid + radius))]


@dataclass
class System:
    names: list
    center: sp.Matrix
    errors: list

    @property
    def size(self):
        return len(self.names)

    @classmethod
    def compile(cls, variables, equations, noises):
        check(0 < len(variables) <= 24 and len(equations) <= 180)
        if not equations:
            return cls(list(map(str, variables)), sp.zeros(0, len(variables) + 1), [])
        m, b = sp.linear_eq_to_matrix(equations, variables)
        raw = m.row_join(-b)
        # Expand only the affine noise coefficients. Nonlinear terms are invalid.
        parts = {}
        base = sp.zeros(*raw.shape)
        for i, expr in enumerate(raw):
            for term, val in expr.expand().as_coefficients_dict().items():
                check(val.is_Rational)
                if term == 1:
                    base[i] = val
                else:
                    check(
                        term in noises,
                        "Уравнения должны быть линейны по показаниям при фиксированных параметрах",
                    )
                    if term not in parts:
                        parts[term] = sp.zeros(*raw.shape)
                    parts[term][i] = val
        return cls(list(map(str, variables)), base, [parts[k] for k in noises if k in parts])

    def residual(self, op, c, rad):
        # |op C [c;1]| <= |op C_x| rad + sum (|op E [c;1]| + |op E_x| rad)
        mid = c.col_join(sp.ones(1, 1))
        block = op * self.center
        bias = block * mid
        width = abs_mat(block[:, :-1]) * rad
        for err in self.errors:
            v = op * err
            width += abs_mat(v * mid) + abs_mat(v[:, :-1]) * rad
        return bias, width

    def independent(self, saved):
        # Exact minimax subproblem when each equation has its own uncertain RHS.
        if not self.errors or any(any(e[:, :-1]) or len(e.todok()) != 1 for e in self.errors):
            return None
        widths = sum((abs_mat(e[:, -1]) for e in self.errors), sp.zeros(self.center.rows, 1))
        if min(widths) <= 0:
            return None
        M = sp.diag(*[1 / v for v in widths]) * self.center
        cols = [tuple(map(Q, M[:, i])) for i in range(M.cols)]
        return best(cols[-1], cols[:-1], set(), old(saved, "minimax"))

    def solve(self, saved=None):
        n = self.size
        rows = self.center.rows
        a = self.center[:, :n]
        b = self.center[:, -1:] if rows else sp.zeros(0, 1)
        report = {"names": self.names, "rows": rows, "errors": len(self.errors), "rank": a.rank()}
        fit = self.independent(saved)
        if fit:
            report["minimax"] = fit
            if Q(fit["distance"]) > 1:
                return report | {"status": "excluded"}
        if report["rank"] < n:
            return report | {"status": "rank_deficient"}
        # Rounding is optional. We retain I-LA and the central residual explicitly.
        L = ((a.T * a).inv() * a.T).applyfunc(nearest)
        c = (-L * b).applyfunc(nearest)
        mid = c.col_join(sp.ones(1, 1))
        R = abs_mat(sp.eye(n) - L * a)
        h = abs_mat(L * self.center * mid)
        for err in self.errors:
            u = L * err
            R += abs_mat(u[:, :n])
            h += abs_mat(u * mid)
        h = h.applyfunc(ceil)
        R = R.applyfunc(ceil)
        report.update(origin=strings(c), offset=strings(h), feedback=encode(R))
        K = sp.eye(n) - R
        if not K.det() or min(inv := K.inv()) < 0:
            return report | {"status": "unresolved"}
        rad = (inv * h).applyfunc(ceil)
        ranges = {name: interval(c[i], rad[i]) for i, name in enumerate(self.names)}
        report.update(radius=strings(rad), ranges=ranges)
        # Independent check using the original rows and the orthogonal residual.
        for kind, op in [("row", sp.eye(rows)), ("projected", sp.eye(rows) - a * L)]:
            bias, width = self.residual(op, c, rad)
            for i in range(rows):
                if abs(bias[i]) > width[i]:
                    return report | {
                        "status": "excluded",
                        "conflict": {
                            "kind": kind,
                            "index": i,
                            "bias": str(bias[i]),
                            "width": str(width[i]),
                        },
                    }
        return report | {"status": "outer"}

    def combination(self, solution, coeffs):
        # Keep correlations when estimating e.g. a difference of nearly equal entries.
        w = sp.Matrix([coeffs])
        a = self.center[:, :-1]
        L = ((a.T * a).inv() * a.T).applyfunc(nearest)
        c = sp.Matrix(list(map(sp.Rational, solution["origin"])))
        rad = sp.Matrix(list(map(sp.Rational, solution["radius"])))
        e = w - w * L * a
        size = (abs_mat(e) * rad)[0]
        mid = c.col_join(sp.ones(1, 1))
        size += abs((w * L * self.center * mid)[0])
        for err in self.errors:
            block = w * L * err
            size += abs((block * mid)[0]) + (abs_mat(block[:, :-1]) * rad)[0]
        return ceil(abs((w * c)[0]) + size)


def compile_law(spec):
    check(set(spec) == {"unknowns", "readings", "equations"})
    names, raw, eq = spec["unknowns"], spec["readings"], spec["equations"]
    check(isinstance(raw, dict) and len(raw) <= 160 and isinstance(eq, list) and 0 < len(eq) <= 180)
    variables = symbols(names)
    language = Expressions(symbols(names + sorted(raw)))
    noises = []
    subs = {}
    for key in sorted(raw):
        band = raw[key]
        check(isinstance(band, list) and len(band) == 2)
        lo, hi = [sp.Rational(num(v)) for v in band]
        check(lo <= hi)
        noise = sp.Dummy(key)
        noises.append(noise)
        subs[language.scope[key]] = (lo + hi) / 2 + (hi - lo) * noise / 2
    equations = [language.parse(v).xreplace(subs) for v in eq]
    check(not language.nonzero, "Переменная в знаменателе")
    try:
        return System.compile(variables, equations, noises)
    except NonlinearError as exc:
        raise ValueError("Нужна линейность по неизвестным") from exc
