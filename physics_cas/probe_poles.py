"""Rational matrix interpolation from incomplete bilinear measurements.

Clear a positive common denominator. Test its coefficient cone by exact
linear programming and certify any proposed physical realization separately.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations_with_replacement, pairwise

import sympy as sp

from .cone import maximize
from .contrast import dot
from .realization import fields, kernel, matrix, residues
from .synthesis import vector


@dataclass(frozen=True)
class Probe:
    z: Q
    left: tuple
    right: tuple

    def form(self):
        for i, j in combinations_with_replacement(range(len(self.left)), 2):
            yield self.left[i] * self.right[j] + (self.left[j] * self.right[i] if i != j else 0)

    def read(self, mat):
        return sum(
            a * mat[i, j] * b for i, a in enumerate(self.left) for j, b in enumerate(self.right)
        )


@dataclass(frozen=True)
class Row:
    probe: Probe
    lo: Q
    hi: Q
    bias: tuple


def _unit(n, j):
    return tuple(Q(int(i == j)) for i in range(n))


def _minus(row):
    return tuple(-x for x in row)


def _pack(weights):
    return [[j, str(w)] for j, w in enumerate(weights) if w]


def _price(rows, goal):
    """Free LP coordinates and a signed inequality certificate, including Farkas."""
    columns = list(zip(*(row for row, _ in rows), strict=True))
    bound = [v for _, v in rows]
    ans = maximize(columns + [_minus(c) for c in columns], bound, goal + _minus(goal))
    size = len(goal)
    if not ans.feasible:
        return None, tuple(-p / ans.value for p in ans.prices)
    return tuple(ans.x[j] - ans.x[j + size] for j in range(size)), ans.prices


def _powers(t, n):
    return tuple(t**i for i in range(n))


class Family:
    def __init__(self, rows, degree, floor, cap):
        self.rows, self.degree, self.floor, self.cap = rows, degree, floor, cap
        self.q = len(rows[0].probe.left)
        self.bias = len(rows[0].bias)
        self.m = cap + degree + 1
        self.start = (cap + 1) * (self.bias + 1)
        self.size = self.start + self.q * (self.q + 1) // 2 * self.m
        self.sides = []
        for j in range(cap + 1):
            d = _unit(self.size, j)
            self.sides.append((_minus(d), Q(0)))
            for i in range(self.bias):
                h = _unit(self.size, (i + 1) * (cap + 1) + j)
                for sign in (1, -1):
                    self.sides.append(
                        (tuple(sign * v - u for v, u in zip(h, d, strict=True)), Q(0))
                    )
        for r in rows:
            # Numerators are in ascending powers of t=z+floor for each
            # symmetric entry. One h polynomial for each common nuisance.
            powers = _powers(r.probe.z + floor, cap + 1)
            tail = tuple(b * x for b in r.bias for x in powers) + self.numerator(r.probe)
            self.sides.extend(
                [
                    (tuple(-r.hi * x for x in powers) + tail, Q(0)),
                    (tuple(r.lo * x for x in powers) + _minus(tail), Q(0)),
                ]
            )

    def numerator(self, probe):
        return tuple(c * x for c in probe.form() for x in _powers(probe.z + self.floor, self.m))

    def normal(self, z):
        d = _powers(z + self.floor, self.cap + 1) + (Q(0),) * (self.size - self.cap - 1)
        return self.sides + [(d, Q(1)), (_minus(d), Q(-1))]

    def endpoints(self, z, goal, proof, basis=()):
        faces = self.normal(z)
        if basis:
            # The exact measurement normals vanish at the solution.
            # Normalizing D at another positive point preserves their independence.
            inv = sp.Matrix([faces[j][0] for j in basis]).inv()
            point = tuple(map(Q, inv[:, 0]))
            dual = tuple(map(Q, inv.T * sp.Matrix(goal)))
        out = {}
        for k, sign in (("low", -1), ("high", 1)):
            target = goal if sign == 1 else _minus(goal)
            if basis:
                x = point
                prices = [Q(0)] * len(faces)
                for j, w in zip(basis, dual, strict=True):
                    prices[j + int(w * sign < 0)] = abs(w)
            else:
                x, prices = _price(faces, target)
            if x is None:
                raise ArithmeticError("Потеряна допустимая нормировка")
            v = dot(x, goal)
            proof.bound(faces, target, sign * v, prices)
            out[k] = {"value": str(v), "weights": _pack(prices), "point": vector(x)}
        return out

    def exact_basis(self, faces):
        # A full rank set of explicit equalities already fixes all coordinates.
        indices = [len(faces) - 2] + [
            len(faces) - 4 - 2 * i for i, r in enumerate(reversed(self.rows)) if r.lo == r.hi
        ]
        if len(indices) < self.size:
            return ()
        pivots = sp.Matrix([faces[i][0] for i in indices]).T.rref()[1]
        return tuple(indices[i] for i in pivots) if len(pivots) == self.size else ()

    def blind(self, query):
        # Denominators are positive at every probe. Only a numerator
        # direction invisible to all training rows can escape to infinity.
        goal = self.numerator(query)
        if not goal:
            return None
        for v in sp.Matrix([self.numerator(r.probe) for r in self.rows]).nullspace():
            value = v.dot(goal)
            if value:
                return vector(v / value)
        return None

    def witness(self, point):
        """Recover and check an actual simple-pole model, or decline this candidate."""
        z = sp.Symbol("z")
        p = self.cap + 1

        def polynomial(offset, n):
            return sp.Poly(
                sum(
                    sp.Rational(point[offset + i]) * (z + sp.Rational(self.floor)) ** i
                    for i in range(n)
                ),
                z,
                domain=sp.QQ,
            )

        d = polynomial(0, p)
        roots = d.ground_roots()
        if len(roots) != d.degree() or any(-x < self.floor for x in roots):
            return None
        # Values at a positive reference always satisfy the nuisance bounds.
        # Recheck them against the original measurements after reconstruction.
        bias = [polynomial(p * (i + 1), p).eval(1) / d.eval(1) for i in range(self.bias)]
        poles = {-x: sp.zeros(self.q) for x in roots}
        contact = [sp.zeros(self.q) for _ in range(self.degree + 1)]
        for a, (i, j) in enumerate(combinations_with_replacement(range(self.q), 2)):
            numer = polynomial(self.start + a * self.m, self.m)
            poly, rem = numer.div(d)
            if poly.degree() > self.degree:
                return None
            for k, mat in enumerate(contact):
                mat[i, j] = mat[j, i] = poly.nth(k)
            for x in roots:
                mat = poles[-x]
                mat[i, j] = mat[j, i] = rem.eval(x) / d.diff().eval(x)
        modes = list(fields(poles))
        actual = residues(modes)
        if any(abs(b) > 1 for b in bias):
            return None
        prediction = []
        for r in self.rows:
            f = kernel(sp.Rational(r.probe.z), actual, contact, self.q)
            v = r.probe.read(f) + dot(bias, r.bias)
            if not r.lo <= v <= r.hi:
                return None
            prediction.append(v)
        return {
            "fields": modes,
            "contact": list(map(matrix, contact)),
            "bias": vector(bias),
            "readings": vector(prediction),
        }

    def brackets(self, coeffs, action):
        """Bound *all* roots using a uniform sign at each separating point."""
        masses = sorted({Q(f["mass_squared"]) for f in action["fields"]})
        if not masses or len(masses) != self.cap:
            return []
        edges = [(Q(c["low"]["value"]), Q(c["high"]["value"])) for c in coeffs]

        def margin(x, s):
            return sum(
                min(a * v, b * v)
                for (a, b), v in zip(
                    edges, (s * (self.floor - x) ** i for i in range(len(edges))), strict=True
                )
            )

        cuts = [self.floor] + [(x + y) / 2 for x, y in pairwise(masses)] + [2 * masses[-1] + 1]
        # Only the floor can be a non-strict endpoint. Internal boundaries
        # have opposite strict signs, forcing full degree and simple roots.
        if margin(cuts[0], 1) < 0 or any(
            margin(x, (-1) ** i) <= 0 for i, x in enumerate(cuts[1:], 1)
        ):
            return []
        bounds = []
        for i, mu in enumerate(masses):
            pair = []
            for a, s in [(cuts[i], (-1) ** i), (cuts[i + 1], -((-1) ** i))]:
                b = mu
                for _ in range(22):
                    t = (a + b) / 2
                    if margin(t, s) >= 0:
                        a = t
                    else:
                        b = t
                pair.append(a)
            bounds.append(vector(pair))
        return bounds


def search(rows, queries, degree, floor, limit, proof):
    record = {"excluded": []}
    for cap in range(limit + 1):
        family = Family(rows, degree, floor, cap)
        faces = family.normal(Q(1))
        zero = (Q(0),) * family.size
        x, prices = _price(faces, zero)
        if x is None:
            proof.bound(faces, zero, -1, prices)
            record["excluded"].append({"cap": cap, "weights": _pack(prices)})
            continue
        record.update(cap=cap, point=vector(x))
        basis = family.exact_basis(faces)
        unique = bool(basis)
        action = family.witness(x)
        if action is None and any(r.lo != r.hi for r in rows):
            centers = [Row(r.probe, (r.lo + r.hi) / 2, (r.lo + r.hi) / 2, r.bias) for r in rows]
            point, _ = _price(Family(centers, degree, floor, cap).normal(Q(1)), zero)
            if point is not None:
                action = family.witness(point)
        record.update(
            status="MINIMAL_POLES" if action else "RELAXED",
            action=action,
            unique_kernel=bool(unique and action),
        )
        if action:
            proof.witness(rows, action)
        else:
            proof.point(faces, x)
        if unique and action:
            record["masses_squared"] = sorted({f["mass_squared"] for f in action["fields"]}, key=Q)
        elif cap:
            coeffs = [family.endpoints(Q(1), _unit(family.size, j), proof) for j in range(cap + 1)]
            record["denominator"] = coeffs
            if action:
                record["mass_intervals"] = family.brackets(coeffs, action)
        forecasts = []
        for query in queries:
            goal = (Q(0),) * family.start + family.numerator(query)
            blind = family.blind(query)
            if blind is not None:
                forecasts.append({"status": "BLIND", "direction": blind})
            else:
                forecasts.append(
                    {"status": "BOUNDED", **family.endpoints(query.z, goal, proof, basis)}
                )
        record["forecasts"] = forecasts
        return record
    return {"status": "EXCLUDED", **record}
