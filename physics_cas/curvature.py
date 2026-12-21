"""Local Einstein, scalar and Maxwell equations from a scalar–tensor action."""

from dataclasses import dataclass
from functools import cached_property

import sympy as sp

from .geometry import Metric

phi = sp.Symbol("phi")


def clean(m):
    return sp.ImmutableMatrix(m).applyfunc(sp.cancel)


@dataclass(frozen=True)
class Coupled:
    """Signature (-,+,...). The R and F² coefficients depend on the scalar field."""

    metric: Metric
    potential: tuple
    scalar: sp.Expr
    curvature: sp.Expr
    kinetic: sp.Expr
    gauge: sp.Expr
    energy: sp.Expr

    def __post_init__(self):
        if len(self.potential) != len(self.metric.coordinates):
            raise ValueError("Нужна одна компонента потенциала на координату")
        for key in ("scalar", "curvature", "kinetic", "gauge", "energy"):
            expr = sp.sympify(getattr(self, key))
            if expr.has(sp.Float, sp.nan, sp.oo, -sp.oo, sp.zoo):
                raise ValueError("Нужны точные конечные выражения")
            if key != "scalar" and expr.has(*self.metric.coordinates):
                raise ValueError(
                    "Коэффициенты действия должны зависеть только от поля и параметров"
                )
            object.__setattr__(self, key, expr)

    @property
    def axes(self):
        return self.metric.coordinates

    @property
    def slots(self):
        return range(len(self.axes))

    def evaluate(self, value):
        return sp.cancel(value.xreplace({phi: self.scalar}))

    def gradient(self, value):
        return sp.ImmutableMatrix([value.diff(x) for x in self.axes])

    def hessian(self, value):
        grad = self.gradient(value)
        out = sp.MutableDenseMatrix(grad.jacobian(self.axes))
        for (k, i, j), gamma in self.metric.connection.items():
            out[i, j] -= gamma * grad[k]
        return clean(out)

    @cached_property
    def trace_connection(self):
        return tuple(
            sp.cancel(sum(self.metric.connection.get((i, i, j), 0) for i in self.slots))
            for j in self.slots
        )

    def divergence(self, mixed):
        """Nabla_i X^i_j including the lower-index connection."""
        values = [
            sum(
                mixed[i, j].diff(x) + self.trace_connection[i] * mixed[i, j]
                for i, x in enumerate(self.axes)
            )
            for j in self.slots
        ]
        for (k, i, j), gamma in self.metric.connection.items():
            values[j] -= gamma * mixed[i, k]
        return clean(values)

    @cached_property
    def strength(self):
        gradient = sp.ImmutableMatrix(self.potential).jacobian(self.axes)
        return clean(gradient.T - gradient)

    @cached_property
    def raised(self):
        inv = self.metric.inverse
        return clean(inv * self.strength * inv)

    @cached_property
    def F2(self):
        return sp.cancel(sp.trace(self.strength.T * self.raised))

    @cached_property
    def scalar_kinetic(self):
        d = self.gradient(self.scalar)
        return sp.cancel(d.dot(self.metric.inverse * d))

    @cached_property
    def ricci_scalar(self):
        return sp.cancel(sp.trace(self.metric.inverse * self.metric.ricci))

    @cached_property
    def einstein(self):
        return clean(
            self.metric.inverse * self.metric.ricci - sp.eye(len(self.axes)) * self.ricci_scalar / 2
        )

    @cached_property
    def maxwell(self):
        """Divergence of an antisymmetric bivector. The upper-index connection cancels."""
        return clean([sum(row) for row in self.maxwell_terms])

    @cached_property
    def maxwell_terms(self):
        H = clean(self.evaluate(self.gauge) * self.raised)
        return tuple(
            tuple(
                t
                for i, x in enumerate(self.axes)
                for t in (H[i, j].diff(x), self.trace_connection[i] * H[i, j])
            )
            for j in self.slots
        )

    @cached_property
    def scalar_terms(self):
        box = sp.cancel(sp.trace(self.metric.inverse * self.hessian(self.scalar)))
        return (
            self.evaluate(self.kinetic) * box,
            self.evaluate(self.kinetic.diff(phi)) * self.scalar_kinetic / 2,
            self.evaluate(self.curvature.diff(phi)) * self.ricci_scalar / 2,
            -self.evaluate(self.energy.diff(phi)),
            -self.evaluate(self.gauge.diff(phi)) * self.F2 / 4,
        )

    @cached_property
    def scalar_equation(self):
        return sp.cancel(sum(self.scalar_terms))

    @cached_property
    def metric_terms(self):
        """Four mixed tensors that sum to the metric equation. Never divide by B(phi)."""
        I = sp.eye(len(self.axes))
        inv = self.metric.inverse
        d = self.gradient(self.scalar)
        B, K, Z, V = map(self.evaluate, (self.curvature, self.kinetic, self.gauge, self.energy))
        h = clean(inv * self.hessian(B))
        return (
            clean(B * self.einstein),
            clean(I * sp.trace(h) - h),
            clean(I * (V + K * self.scalar_kinetic / 2) - K * inv * d * d.T),
            clean(Z * (I * self.F2 / 4 - self.raised * self.strength.T)),
        )

    @cached_property
    def metric_equation(self):
        return clean(sum(self.metric_terms, sp.zeros(len(self.axes))))

    @cached_property
    def identities(self):
        """The two differential identities hold before any field equation is imposed."""
        coordinate = clean(
            self.divergence(self.metric_equation)
            + self.scalar_equation * self.gradient(self.scalar)
            + self.strength * self.maxwell
        )
        gauge = sp.cancel(
            sum(
                self.maxwell[i].diff(x) + self.trace_connection[i] * self.maxwell[i]
                for i, x in enumerate(self.axes)
            )
        )
        return tuple(coordinate) + (gauge,)

    def equations(self):
        for i, x in enumerate(self.axes):
            for j, y in enumerate(self.axes):
                yield f"metric({x},{y})", self.metric_equation[i, j]
            yield f"maxwell({x})", self.maxwell[i]
        yield "scalar", self.scalar_equation
