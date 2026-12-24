"""Exact generic prediction and algebraic tests with unknown source strengths."""

from fractions import Fraction as Q
from itertools import combinations

import sympy as sp
from sympy.polys.matrices import DomainMatrix

from .coherence_design import minimax
from .coherence_models import check
from .contrast import dot
from .latent_fit import strings
from .responses import primitive


def pivots(matrix):
    if not matrix.rows or not matrix.cols:
        return ()
    return DomainMatrix.from_Matrix(matrix).rref_den()[2]


class Design:
    def __init__(self, p):
        self.p = p
        self.rows = p.observations | p.probes | p.targets
        self.sources = sorted({r.source for r in self.rows.values()})
        self.n = len(p.channels)
        self.columns = {s: self.n + i for i, s in enumerate(self.sources)}
        self.x = sp.symbols("x:" + str(self.n))
        self.y = dict(zip(self.rows, sp.symbols("y:" + str(len(self.rows))), strict=True))
        self.image = {
            k: sum(a * x for a, x in zip(r.band.row, self.x, strict=True))
            for k, r in self.rows.items()
        }
        self.generic = self.matrix(self.image)
        self.formal = self.matrix(self.y)

    def matrix(self, values):
        return {
            k: [*r.band.row, *[-values[k] if r.source == s else 0 for s in self.sources]]
            for k, r in self.rows.items()
        }

    def basis(self, keys):
        return [keys[i] for i in pivots(sp.Matrix([self.generic[k] for k in keys]).T)]

    def columns_for(self, basis, target):
        # The vector (x,1,...,1) annihilates all rows, so removing this
        # particular column never reduces the generic row rank.
        j = self.columns[self.rows[target].source]
        indices = [i for i in range(self.n + len(self.sources)) if i != j]
        a = sp.Matrix([self.generic[k] for k in basis])
        cols = [indices[i] for i in pivots(a[:, indices])] if basis else []
        check(len(cols) == len(basis))
        return cols

    def identity(self, basis, target, proof):
        # Keep the fundamental circuit. Extra basis rows can insert
        # factors that vanish precisely at a zero response.
        basis = [k for k in basis if target in self.basis([i for i in basis if i != k] + [target])]
        labels = [*basis, target]
        cols = self.columns_for(basis, target) + [self.columns[self.rows[target].source]]
        mat = sp.Matrix([self.formal[k] for k in labels])[:, cols]
        poly = sp.Poly(mat.det(method="domain-ge"), *(self.y[k] for k in labels))
        check(poly.degree(self.y[target]) == 1)
        terms = []
        for powers, w in zip(poly.monoms(), primitive(sp.Matrix(poly.coeffs())), strict=True):
            check(max(powers) == 1)
            terms.append([str(w), [k for k, a in zip(labels, powers, strict=True) if a]])
        # A common source monomial factors out of every term, including
        # at zero strength. Independently expand the remaining polynomial.
        groups = {tuple(sorted(self.rows[k].source for k in keys)) for _, keys in terms}
        check(len(groups) == 1)
        check(
            sp.expand(sum(int(w) * sp.prod(self.image[k] for k in keys) for w, keys in terms)) == 0
        )
        out = {"solve": target, "degree": len(terms[0][1]), "terms": terms}
        if proof:
            proof.identity(self, out)
        return out

    def ambiguity(self, basis, target, proof):
        # Find an exact specialization at which the added row raises rank.
        labels = [*basis, target]
        cols = self.columns_for(labels, target)
        mat = sp.Matrix([self.generic[k] for k in labels])[:, cols]
        poly = mat.det(method="domain-ge")
        check(poly != 0)
        point = []
        for x in self.x:
            degree = int(sp.degree(poly, x))
            for j in range(1, degree + 2):
                v = poly.subs(x, j)
                if sp.expand(v) != 0:
                    point.append(Q(j))
                    poly = v
                    break
            else:
                raise ArithmeticError("Отсутствует специализация")
        subs = dict(zip(self.x, point, strict=True))
        delta = mat.subs(subs).inv()[:, -1]
        d = [Q(0)] * (self.n + len(self.sources))
        for i, v in zip(cols, delta, strict=True):
            d[i] = Q(v)
        scale = 1 / (1 + max(map(abs, d)))
        other = [x + scale * v for x, v in zip(point, d[: self.n], strict=True)]
        gains = {s: 1 / (1 + scale * d[j]) for s, j in self.columns.items()}
        first, second = {}, {}
        for k, r in self.rows.items():
            a = tuple(map(Q, r.band.row))
            first[k] = dot(point, a)
            second[k] = gains[r.source] * dot(other, a)
        check(first[target] != second[target])
        return (
            {
                "base": strings(point),
                "shifted": strings(other),
                "gains": {s: str(v) for s, v in gains.items()},
                "values": strings((first[target], second[target])),
            },
            first,
            second,
        )

    def explain(self, observed, proof):
        basis = self.basis(observed)
        relations = [self.identity(basis, k, proof) for k in observed if k not in basis]
        predictions = {}
        for k in self.p.targets:
            if k not in self.basis([*basis, k]):
                predictions[k] = {"relation": self.identity(basis, k, proof)}
            else:
                record, a, b = self.ambiguity(basis, k, proof)
                check(all(a[i] == b[i] for i in observed))
                if proof:
                    proof.worlds(self, observed, k, record)
                predictions[k] = {"ambiguity": record}
        return {"rank": len(basis), "basis": basis, "relations": relations, "targets": predictions}

    def nullspace(self, keys, proof):
        matrix = sp.Matrix([self.rows[k].band.row for k in keys])
        result = []
        for v in matrix.nullspace():
            direction = primitive(v)
            result.append({k: str(a) for k, a in zip(self.p.channels, direction, strict=True) if a})
            if proof:
                proof.invisible(self, keys, direction)
        return result

    def study(self, proof=None):
        p = self.p
        initial = list(p.observations)
        current = self.explain(initial, proof)
        plans = []
        for n in range(len(p.probes) + 1):
            for names in combinations(p.probes, n):
                cost = sum(p.costs[k] for k in names)
                if cost > p.budget:
                    continue
                basis = self.basis([*current["basis"], *names])
                found = [k for k in p.targets if k not in self.basis([*basis, k])]
                plans.append({"add": list(names), "cost": cost, "predict": found})

        def score(r):
            return -len(r["predict"]), r["cost"]

        best = min(map(score, plans))
        optimal = [i for i, r in enumerate(plans) if score(r) == best]
        plan = plans[optimal[0]]
        proposed = self.explain(initial + plan["add"], proof) if plan["add"] else current
        return {
            "current": current,
            "blind": self.nullspace(initial, proof),
            "blind_with_probes": self.nullspace(initial + list(p.probes), proof),
            "minimax": minimax(p, plans, proof),
            "plans": plans,
            "optimal": optimal,
            "selected": plan,
            "proposed": proposed if plan["add"] else None,
        }
