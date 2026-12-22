"""Spatial operators on periodic samples, spectral modes and finite symmetric graphs."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cached_property
from itertools import combinations

import sympy as sp

from .bridge_models import num
from .drive_models import check, integer, matrix
from .expressions import symbols
from .passive_models import vector


def labels(raw):
    check(isinstance(raw, dict))
    symbols(list(raw))
    return sorted(raw)


@dataclass
class Profile:
    step: Q
    values: tuple
    laplacian: sp.Matrix

    def spatial(self, j):
        u = sp.Matrix(self.values)
        for _ in range(j):
            u = self.laplacian * u
        return tuple(map(Q, u))

    @cached_property
    def space(self):
        # First dependence of f,Lf,... closes the exact invariant subspace.
        basis = sp.Matrix(self.values)
        while True:
            w = self.laplacian * basis[:, -1]
            extended = basis.row_join(w)
            ker = extended.nullspace()
            if ker:
                last = -ker[0][:-1, 0] / ker[0][-1]
                companion = sp.eye(basis.cols)[:, 1:].row_join(last)
                check(self.laplacian * basis == basis * companion)
                return basis, companion
            check(
                basis.cols < 12,
                "Размер пространства пространственных профилей при прогнозе превышает 12",
            )
            basis = extended


def profile(raw):
    check(isinstance(raw, dict))
    if set(raw) == {"eigenvalue"}:
        q = num(raw["eigenvalue"])
        check(q >= 0)
        return Profile(Q(0), (Q(1),), sp.Matrix([[q]]))
    if set(raw) == {"values", "operator"}:
        n = integer(len(raw["values"]), 1, 48)
        op = matrix(raw["operator"], n, n)
        check(op == op.T, "Оператор должен быть симметричным")
        h = Q(0)
        data = vector(raw["values"], n)
    else:
        check(set(raw) == {"step", "values"} or set(raw) == {"step", "cosine", "size"})
        h = num(raw["step"])
        check(h > 0)
        if "values" in raw:
            n = integer(len(raw["values"]), 3, 96)
            data = vector(raw["values"], n)
        else:
            n = integer(raw["size"], 3, 96)
            c = num(raw["cosine"])
            values = [Q(1), c]
            for _ in range(n):
                values.append(2 * c * values[-1] - values[-2])
            check(values[n:] == [1, c], "Косинус не задаёт периодическую моду на этой сетке")
            data = tuple(values[:n])
        op = sp.zeros(n)
        for i in range(n):
            op[i, i] = 2
            op[i, (i + 1) % n] = op[i, (i - 1) % n] = -1
        op = op / sp.Rational(h * h)
    check(any(data))
    return Profile(h, data, op)


@dataclass
class Run:
    label: str
    profile: Profile
    site: int
    directions: tuple
    cost: int
    steps: int = 1


@dataclass
class Experiment:
    fields: tuple
    dt: Q
    error: Q
    terms: tuple
    runs: dict
    tests: dict
    data: dict
    opened: dict
    observed: dict
    budget: int
    denominator: int

    @property
    def size(self):
        return len(self.fields)

    @property
    def width(self):
        return self.size * len(self.terms)

    def design(self, run):
        # Measurements after one time step, X_{-1}=X_0=f d.
        v = run.profile
        row = [v.spatial(m)[run.site] * v.step**p * self.dt**2 for m, p in self.terms]
        return [tuple(t * x for t in row for x in d) for d in run.directions]

    def plans(self):
        pool = [k for k in self.runs if k not in self.data]
        choices = []
        for k in range(1, min(len(pool), self.budget) + 1):
            for keys in combinations(pool, k):
                cost = sum(self.runs[t].cost for t in keys)
                if cost <= self.budget:
                    choices.append((cost, k, keys))
                    check(len(choices) <= 96, "Слишком много планов")
        return sorted(choices)

    def training(self):
        rows = []
        outputs = [[] for _ in self.fields]
        for name, table in sorted((self.data | self.opened).items()):
            run = self.runs[name]
            rows.extend(self.design(run))
            for d, y in zip(run.directions, table, strict=True):
                for i, r in enumerate(outputs):
                    r.append(run.profile.values[run.site] * d[i] - y[i])
        return rows, outputs


def read(spec):
    required = {"fields", "dt", "error", "terms", "profiles", "runs", "data"}
    check(
        isinstance(spec, dict)
        and required
        <= set(spec)
        <= required | {"budget", "opened", "tests", "observed", "denominator", "references"}
    )
    n = integer(len(symbols(spec["fields"])), 1, 4)
    terms = spec["terms"]
    check(isinstance(terms, list) and 1 <= len(terms) and len(terms) * n <= 8)
    check(all(isinstance(v, list) and len(v) == 2 for v in terms))
    terms = tuple((integer(m, 0, 4), integer(p, 0, 6)) for m, p in terms)
    check(len(set(terms)) == len(terms))
    dt, error = num(spec["dt"]), num(spec["error"])
    check(dt > 0 and error >= 0)
    raw = spec["profiles"]
    check(1 <= len(raw) <= 32)
    profiles = {k: profile(raw[k]) for k in labels(raw)}

    def runs(raw, test=False):
        result = {}
        for key in labels(raw):
            entry = raw[key]
            check(isinstance(entry, list) and len(entry) == 4)
            name, site, values, k = entry
            f = profiles[name]
            site = integer(site, 0, len(f.values) - 1)
            if test:
                ds = [vector(values, n)]
                cost, steps = 0, integer(k, 1, 24)
            else:
                check(isinstance(values, list) and 1 <= len(values) <= 8)
                ds = [vector(v, n) for v in values]
                cost, steps = integer(k, 1, 10000), 1
            check(all(any(d) for d in ds))
            result[key] = Run(key, f, site, tuple(ds), cost, steps)
        return result

    inputs = runs(spec["runs"])
    tests = runs(spec.get("tests", {}), True)
    check(1 <= len(inputs) <= 16 and len(tests) <= 8 and not set(inputs) & set(tests))
    check(sum(len(r.directions) for r in inputs.values()) <= 48)

    def data(raw, group):
        values = {}
        for key in labels(raw):
            r = group[key]
            count = r.steps if group is tests else len(r.directions)
            check(isinstance(raw[key], list) and len(raw[key]) == count)
            values[key] = [vector(v, n) for v in raw[key]]
        return values

    seed = data(spec["data"], inputs)
    opened = data(spec.get("opened", {}), inputs)
    observed = data(spec.get("observed", {}), tests)
    check(seed and not set(seed) & set(opened))
    return Experiment(
        tuple(spec["fields"]),
        dt,
        error,
        terms,
        inputs,
        tests,
        seed,
        opened,
        observed,
        integer(spec.get("budget", 0), 0, 100000),
        integer(spec.get("denominator", 256), 0, 2048),
    )
