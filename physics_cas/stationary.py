"""Follow a local minimum and an index-one saddle of affine families.

The ordering coordinate is a linear functional on fields (e.g. log volume).
At a fold we keep this coordinate fixed and vary the external coefficient.
The augmented system stays regular through a simple collision. These are
numerical branch diagnostics, not a global or interval existence proof.
"""

from dataclasses import dataclass
from itertools import pairwise
from math import sqrt

import numpy as np

from .second_order import Jet


class BranchError(ValueError):
    pass


def require(ok, text):
    if not ok:
        raise BranchError(text)


def magnitude(v):
    return float(np.max(np.abs(v)))


@dataclass(frozen=True, slots=True, eq=False)
class Point:
    y: np.ndarray
    controls: np.ndarray
    energy: Jet
    terms: tuple
    spectator: float
    tangent: np.ndarray
    curvature: float
    transverse: float
    coordinate: float

    @property
    def forces(self):
        return np.array([u.grad for u in self.terms])

    @property
    def slopes(self):
        return self.forces @ self.tangent

    def response(self):
        """Second derivatives of the stationary energy w.r.t. the controls."""
        f = self.forces
        return -f @ np.linalg.solve(self.energy.hess, f.T)


@dataclass(frozen=True, slots=True, eq=False)
class Crossing:
    point: Point
    t: float
    slope: float


@dataclass(frozen=True, slots=True, eq=False)
class Fold:
    point: Point
    t: float
    forcing: float
    cubic: float
    cubic_check: float
    normal_form: float
    branch: tuple

    def derivative(self, variation):
        """Derivative of the merger parameter when the direction changes."""
        return -self.t * (self.point.slopes @ variation) / self.forcing


class Family:
    def __init__(self, evaluate, coordinate, tol=2e-12):
        # evaluate returns the reference jet, perturbation jets, then the
        # least curvature in a decoupled block (+inf for an empty block).
        self.evaluate = evaluate
        self.v = np.array(coordinate, dtype=float)
        require(self.v.ndim == 1 and magnitude(self.v) > 0, "Нужна ненулевая координата")
        self.transverse = np.linalg.qr(self.v[:, None], mode="complete")[0][:, 1:]
        self.tol = tol

    def energy(self, data, controls):
        result = data[0]
        for u, c in zip(data[1:-1], controls, strict=True):
            if c:
                result += u * float(c)
        return result

    def bordered(self, h, column):
        a = np.empty((len(self.v) + 1,) * 2)
        a[:-1, :-1] = h
        a[:-1, -1] = column
        a[-1, :-1] = self.v
        a[-1, -1] = 0.0
        return a

    def point(self, y, a, data, jet, pressure=0.0):
        # h is the tangent obtained by minimizing all transverse coordinates.
        # The multiplier in H h = k v^T equals the relaxed second derivative k.
        rhs = np.zeros(len(y) + 1)
        rhs[-1] = 1.0
        h = jet.hess
        result = np.linalg.solve(self.bordered(h, -self.v), rhs)
        bt = self.transverse
        transverse = np.linalg.eigvalsh(bt.T @ h @ bt)[0] if bt.shape[1] else float("inf")
        require(transverse > 0 and data[-1] > 0, "Нарушена поперечная устойчивость")
        require(
            np.isfinite(jet.value) and magnitude(jet.grad - pressure * self.v) < self.tol,
            "Ненулевой градиент",
        )
        return Point(
            y,
            a,
            jet,
            data[1:-1],
            float(data[-1]),
            result[:-1],
            float(result[-1]),
            float(transverse),
            float(self.v @ y),
        )

    def profile(self, seed, controls, height):
        """Relax the transverse coordinates, returning the constrained point and slope."""
        y = np.array(seed, dtype=float)
        a = np.array(controls, dtype=float)
        pressure = 0.0
        for _ in range(20):
            data = self.evaluate(y)
            jet = self.energy(data, a)
            r = np.empty(len(y) + 1)
            r[:-1] = jet.grad - pressure * self.v
            r[-1] = self.v @ y - height
            delta = np.linalg.solve(self.bordered(jet.hess, -self.v), r)
            if magnitude(r) < self.tol and magnitude(delta) < 10 * self.tol:
                return self.point(y, a, data, jet, pressure), float(pressure)
            y -= delta[:-1]
            pressure -= delta[-1]
        raise BranchError("Нет сходимости на сечении")

    def at(self, y, controls, index=None):
        """Fix the external coefficients. Use only away from singular points."""
        a = np.array(controls, dtype=float)
        y = np.array(y, dtype=float)
        for _ in range(24):
            data = self.evaluate(y)
            jet = self.energy(data, a)
            delta = np.linalg.solve(jet.hess, jet.grad)
            if magnitude(jet.grad) < self.tol and magnitude(delta) < 10 * self.tol:
                z = self.point(y, a, data, jet)
                if index is not None:
                    require(z.curvature * (1 - 2 * index) > 0, "Другой индекс стационарной точки")
                return z
            y -= delta
        raise BranchError("Нет сходимости при заданных коэффициентах")

    def slice(self, seed, start, direction, height, t):
        """Solve grad E=0 and v.y=height varying a single ray parameter t."""
        y = np.array(seed, dtype=float)
        direction = np.asarray(direction)
        for _ in range(20):
            data = self.evaluate(y)
            a = start + t * direction
            jet = self.energy(data, a)
            force = direction @ np.array([op.grad for op in data[1:-1]])
            residual = np.empty(len(y) + 1)
            residual[:-1] = jet.grad
            residual[-1] = self.v @ y - height
            delta = np.linalg.solve(self.bordered(jet.hess, force), residual)
            if magnitude(residual) < self.tol and magnitude(delta) < 30 * self.tol:
                p = self.point(y, a, data, jet)
                drive = p.tangent @ force
                require(drive < 0, "Поправка не понижает наклон вдоль выбранной ветви")
                return Crossing(p, float(t), float(-p.curvature / drive))
            y -= delta[:-1]
            t -= delta[-1]
        raise BranchError("Нет сходимости при заданной координате")

    def along_tangent(self, point, h):
        """Contract the third derivative tensor with the relaxed tangent."""
        v = point.tangent

        def entry(alpha):
            jet = self.energy(self.evaluate(point.y + alpha * v), point.controls)
            return jet.hess

        return (entry(-2 * h) - entry(2 * h) + 8 * (entry(h) - entry(-h))) / (12 * h)

    def third(self, point, h):
        """At a null tangent the full third derivative equals the relaxed one."""
        return point.tangent @ self.along_tangent(point, h) @ point.tangent

    def bend(self, fold, direction, variation):
        """Second derivative of the fold distance for an affine change in direction."""
        p = fold.point
        h, H = p.tangent, p.energy.hess
        t1 = fold.derivative(variation)
        coefficients = t1 * np.asarray(direction) + fold.t * np.asarray(variation)
        force = coefficients @ p.forces
        curv = sum(c * op.hess for c, op in zip(coefficients, p.terms, strict=True))
        rhs = np.append(-force, 0.0)
        # The transverse linear solve leaves the displacement along h undetermined.
        z = np.linalg.solve(self.bordered(H, self.v), rhs)[:-1]
        dh = self.along_tangent(p, 1e-4)
        # The derivative of the simple zero eigenvalue fixes that displacement.
        shift = -(h @ curv @ h + z @ dh @ h) / (h @ dh @ h)
        dy = z + shift * h
        require(magnitude(H @ dy + force) < 1.0e-9, "Не согласуются производные вдоль границы")
        rhs = dy @ dh @ dy + 2 * h @ curv @ dy + 2 * t1 * (p.slopes @ variation)
        return float(-rhs / fold.forcing), float(shift)

    def fold(self, low, high, direction, samples=8):
        """Locate a simple collision on the graph t(coordinate)."""
        a = low.controls
        d = np.array(direction, dtype=float)
        width = high.coordinate - low.coordinate
        require(np.array_equal(high.controls, a) and width > 0 and samples >= 2, "Не задана пара")
        require(high.curvature < 0 < low.curvature, "Нужны минимум и седло")

        def initial(point):
            drive = point.slopes @ d
            require(drive < 0, "Нет поперечного пересечения с лучом параметров")
            return Crossing(point, 0.0, float(-point.curvature / drive))

        rows = [initial(low)]
        for j in range(1, samples):
            v = j / samples
            y = (1 - v) * low.y + v * high.y
            z = self.slice(y, a, d, low.coordinate + v * width, rows[-1].t)
            require(z.t > 0, "Ветвь вышла в область обратного знака")
            rows.append(z)
        rows.append(initial(high))
        # Keep a sign bracket and interpolate within it. No inverse of the
        # full Hessian is needed, even arbitrarily close to the merger.
        flips = [(x, y) for x, y in pairwise(rows) if x.slope >= 0 > y.slope]
        require(len(flips) == 1, "Нужно изолировать один поворот ветви")
        left, right = flips[0]
        closest = left
        for _ in range(50):
            if abs(closest.slope) < 2e-10:
                break
            u = left.slope / (left.slope - right.slope)
            m, n = left.point, right.point
            # Only allow a secant close to an endpoint near a resolved zero.
            if (u < 0.01 or u > 0.99) and min(abs(left.slope), abs(right.slope)) > 1e-5:
                u = 0.5
            h = m.coordinate + u * (n.coordinate - m.coordinate)
            q = self.slice((1 - u) * m.y + u * n.y, a, d, h, (1 - u) * left.t + u * right.t)
            closest = q if abs(q.slope) < abs(closest.slope) else closest
            if q.slope > 0:
                left = q
            else:
                right = q
        p = closest.point
        require(
            abs(closest.slope) < 2e-9 and magnitude(p.energy.hess @ p.tangent) < 1e-9,
            "Нулевая мода не подтверждена",
        )
        forcing = float(p.slopes @ d)
        third = float(self.third(p, 2e-4))
        compare = float(self.third(p, 1e-4))
        require(third < 0 and abs(third - compare) < abs(third) * 1e-5, "Вырожденный поворот")
        prefactor = (4 / 3) * abs(forcing) * sqrt(2 * forcing / third)
        require(closest.t >= max(x.t for x in rows) - 1e-10, "Найден другой поворот")
        return Fold(p, closest.t, forcing, third, compare, prefactor, tuple(rows))
