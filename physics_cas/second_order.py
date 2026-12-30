"""Small second-order jets and chain rules for real stationary problems.

For a scalar output use samples of the value, covector and Hessian in
the original coordinates.  A primitive may also return its own local
derivatives, e.g. moments of a heat kernel with respect to metric entries.
"""

from dataclasses import dataclass
from math import exp as scalar_exp
from math import log as scalar_log

import numpy as np


@dataclass(frozen=True, slots=True, eq=False)
class Jet:
    value: float
    grad: np.ndarray
    hess: np.ndarray
    __array_priority__ = 1000

    def __neg__(self):
        return Jet(-self.value, -self.grad, -self.hess)

    def __add__(self, y):
        if isinstance(y, Jet):
            return Jet(self.value + y.value, self.grad + y.grad, self.hess + y.hess)
        return Jet(self.value + float(y), self.grad, self.hess)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if not isinstance(y, Jet):
            k = float(y)
            return Jet(k * self.value, k * self.grad, k * self.hess)
        m = self.grad[:, None] * y.grad
        return Jet(
            self.value * y.value,
            self.grad * y.value + y.grad * self.value,
            self.hess * y.value + y.hess * self.value + m + m.T,
        )

    __rmul__ = __mul__

    def __truediv__(self, y):
        return self * (y**-1 if isinstance(y, Jet) else 1.0 / float(y))

    def __rtruediv__(self, y):
        return self**-1 * y

    def unary(self, v, d, dd):
        return Jet(v, d * self.grad, d * self.hess + (dd * self.grad)[:, None] * self.grad)

    def __pow__(self, k):
        if k == 2:
            return self.unary(self.value**2, 2 * self.value, 2.0)
        if k == 1:
            return self
        if k == 0:
            return self.unary(1.0, 0.0, 0.0)
        v = self.value**k
        d = k * self.value ** (k - 1)
        return self.unary(v, d, k * (k - 1) * self.value ** (k - 2))

    def exp(self):
        y = scalar_exp(self.value)
        return self.unary(y, y, y)

    def log(self):
        return self.unary(scalar_log(self.value), 1 / self.value, -1 / self.value**2)


def variables(values):
    eye = np.eye(len(values))
    zero = np.zeros_like(eye)
    zero.flags.writeable = eye.flags.writeable = False
    return tuple(Jet(float(v), g, zero) for v, g in zip(values, eye, strict=True))


def lift(inputs, value, grad, hess):
    """Pull back a scalar function from the coordinates in inputs."""
    jac = np.asarray([v.grad for v in inputs])
    out = jac.T @ hess @ jac
    for j, x in enumerate(inputs):
        out += grad[j] * x.hess
    return Jet(float(value), grad @ jac, (out + out.T) * 0.5)
