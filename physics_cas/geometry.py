"""Exact coordinate geometry for geodesic tests of static force models."""

from dataclasses import dataclass
from functools import cached_property
from itertools import product
from types import MappingProxyType

import sympy as sp


@dataclass(frozen=True)
class Metric:
    """An exact symmetric metric in one chart, restricted to its regular locus."""

    coordinates: tuple
    matrix: sp.ImmutableMatrix

    def __post_init__(self):
        object.__setattr__(self, "coordinates", tuple(self.coordinates))
        n = len(self.coordinates)
        if (
            not n
            or len(set(self.coordinates)) != n
            or not all(isinstance(q, sp.Symbol) for q in self.coordinates)
        ):
            raise ValueError("Expected distinct coordinate symbols")
        g = sp.ImmutableMatrix(self.matrix)
        if g.shape != (n, n) or g != g.T:
            raise ValueError("Expected a symmetric metric in the specified chart")
        if g.has(sp.Float, sp.oo, -sp.oo, sp.zoo, sp.nan):
            raise ValueError("Use exact finite metric coefficients")
        if not sp.cancel(g.det(method="domain-ge")):
            raise ValueError("Identically singular metric")
        object.__setattr__(self, "matrix", g)

    @cached_property
    def inverse(self):
        return self.matrix.inv(method="DM").applyfunc(sp.expand)

    @cached_property
    def connection(self):
        """Nonzero Christoffel symbols, keyed by (upper, lower, lower)."""
        g, xs = self.matrix, self.coordinates
        indices = range(len(xs))
        dg = [g.diff(coord) for coord in xs]
        gamma = {}
        for i, j, k in product(indices, repeat=3):
            if j > k:
                continue
            value = sp.cancel(
                sum(self.inverse[i, l] * (dg[j][l, k] + dg[k][l, j] - dg[l][j, k]) for l in indices)
                / 2
            )
            if value != 0:
                gamma[i, j, k] = gamma[i, k, j] = value
        return MappingProxyType(gamma)

    def acceleration(self, tangent):
        """Affine coordinate acceleration from the geodesic equation."""
        if len(tangent) != len(self.coordinates):
            raise ValueError("Expected one velocity per coordinate")
        result = [sp.S.Zero] * len(tangent)
        for (i, j, k), value in self.connection.items():
            result[i] -= value * tangent[j] * tangent[k]
        return tuple(map(sp.cancel, result))

    @cached_property
    def ricci(self):
        """R_ij = R^k_ikj with the derivative of Gamma^k_ij positive."""
        xs = self.coordinates
        indices = range(len(xs))
        G = self.connection
        trace = [sum(G.get((k, i, k), sp.S.Zero) for k in indices) for i in indices]
        out = sp.zeros(len(xs))
        for i, j in product(indices, repeat=2):
            value = -trace[i].diff(xs[j])
            for k in indices:
                v = G.get((k, i, j), sp.S.Zero)
                value += v.diff(xs[k]) + v * trace[k]
                for l in indices:
                    value -= G.get((k, i, l), 0) * G.get((l, j, k), 0)
            out[i, j] = sp.cancel(value)
        if out != out.T:
            raise ArithmeticError("Ricci tensor lost symmetry")
        return sp.ImmutableMatrix(out)


@dataclass(frozen=True)
class Reduction:
    fiber_speed: sp.Expr
    null_speed: sp.Expr
    acceleration: tuple[sp.Expr, ...]


class StaticLift:
    """Flat spatial chart, one null pair and one unit spacelike fiber.

    The time, null and fiber directions are cyclic. The geodesic is
    parametrized by t. The charge-to-mass ratio is scale * p_fiber/p_null.
    """

    def __init__(self, coordinates, gravity, electric, vector, scale):
        self.spatial = tuple(coordinates)
        n = len(self.spatial)
        scale = sp.sympify(scale)
        if not n or len(vector) != n:
            raise ValueError("Use one vector potential component per spatial coordinate")
        if scale.is_zero or scale.has(*self.spatial, sp.Float, sp.oo, -sp.oo, sp.zoo, sp.nan):
            raise ValueError("The charge scale must be a nonzero constant")
        self.scale = scale
        aux = sp.symbols("time null fiber")
        if scale.has(*aux) or set(aux).intersection(self.spatial):
            raise ValueError("Reserved auxiliary coordinate")
        # Assemble the metric by adding the square of a one-form.
        g = sp.eye(n + 3)
        g[n, n], g[n + 1, n + 1], g[n + 2, n + 2] = -2 * sp.sympify(gravity), 0, 0
        g[n, n + 1] = g[n + 1, n] = 1
        omega = sp.ImmutableMatrix([*(scale * w for w in vector), -scale * electric, 0, 1])
        g += omega * omega.T
        if g.has(*aux):
            raise ValueError("The three auxiliary coordinates must be cyclic")
        self.metric = Metric(self.spatial + aux, g)

    def reduce(self, velocity, charge_mass):
        """Solve the fiber momentum and null constraints before projecting."""
        n = len(self.spatial)
        if any(
            sp.sympify(v).has(sp.Float, sp.oo, -sp.oo, sp.zoo, sp.nan)
            for v in [*velocity, charge_mass]
        ):
            raise ValueError("Expected exact finite initial data")
        if len(velocity) != n:
            raise ValueError("Use one velocity per spatial coordinate")
        ds, du = sp.Dummy("ds"), sp.Dummy("du")
        g = self.metric.matrix
        tangent = sp.Matrix([*velocity, 1, du, ds])
        momenta = g * tangent
        relation = self.scale * momenta[-1] - charge_mass * momenta[-2]
        speed = sp.solve(relation, ds)[0]
        tangent = tangent.subs(ds, speed)
        norm = sp.expand(tangent.dot(g * tangent))
        drift = sp.solve(norm, du)[0]
        tangent = tangent.subs(du, drift)
        acc = self.metric.acceleration(tangent)
        if acc[n] != 0 or sp.cancel(norm.subs(du, drift)) != 0:
            raise ArithmeticError("Invalid affine time or null constraint")
        return Reduction(speed, drift, acc[:n])
