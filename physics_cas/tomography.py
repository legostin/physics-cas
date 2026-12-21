"""Recover canonical profiles from local metric data without reading the matter fields."""

from dataclasses import dataclass
from functools import cached_property

import sympy as sp

from .profiles import Profiles
from .spherical import Shell, einstein, integrate
from .taylor import Jet, rational


def gauge_branches(shell, W):
    """Solve P² G² - W G + Q² = 0 to exactly the precision justified by W."""
    q, p = shell.electric, shell.magnetic
    if not (q or p):
        if W.first is not None:
            raise ValueError("Геометрия несовместима с нулевыми зарядами")
        return "UNCONSTRAINED", ()
    if W.c[0] <= 0:
        raise ValueError("Геометрия несовместима с положительным G")
    if not q or not p:
        return "UNIQUE", (q**2 / W if q else W / p**2,)
    discr = W**2 - 4 * p**2 * q**2
    k = discr.first
    if k is None:
        # (P² G - |PQ|)^2 = G P² (W - 2 |PQ|).
        return "COINCIDENT", ((W / (2 * p**2)).cut(W.order // 2),)
    if k % 2 or discr.c[k] <= 0:
        raise ValueError("Дискриминант не имеет вещественного аналитического корня")
    root = Jet((0,) * (k // 2) + Jet(discr.c[k:]).sqrt().c)
    return "RECIPROCAL", tuple((W + sign * root) / (2 * p**2) for sign in (1, -1))


@dataclass(frozen=True)
class Measurement:
    shell: Shell
    norm: Jet
    lapse: Jet

    def __post_init__(self):
        if self.norm.order != self.lapse.order or self.norm.order < 3 or self.norm.c[0] <= 0:
            raise ValueError("Нужны два ряда одного порядка от трёх при N > 0")

    @property
    def order(self):
        return self.norm.order

    @cached_property
    def radius(self):
        return Jet.coordinate(self.shell.radius, self.order)

    @cached_property
    def scalar(self):
        # Fix s=0 at the anchor and the increasing orientation in each experiment.
        speed2 = self.shell.n * self.lapse.derivative() / self.radius
        if not speed2.c[0]:
            raise ValueError("Нет регулярной обратной скалярной координаты")
        return speed2.sqrt().integral()

    @cached_property
    def inverse(self):
        return self.scalar.reverse()

    @cached_property
    def tensors(self):
        return einstein(self.shell.n, self.radius, self.norm, self.lapse)

    @cached_property
    def energy(self):
        _, rr, angular = self.tensors
        return (-(rr + angular) / 2).at(self.inverse)

    @cached_property
    def weight(self):
        tt, _, angular = self.tensors
        return (self.radius ** (2 * self.shell.n) * (angular - tt)).at(self.inverse)

    @cached_property
    def total(self):
        tt, rr, _ = self.tensors
        return (-(tt + rr) / 2).at(self.inverse)

    @cached_property
    def factor(self):
        return (1 / (2 * self.radius ** (2 * self.shell.n))).at(self.inverse)

    @cached_property
    def branches(self):
        return gauge_branches(self.shell, self.weight)

    def check(self, witness):
        sol = integrate(self.shell, self.norm.c[0], self.scalar.c[1], witness, self.order)
        if sol.norm != self.norm or sol.lapse != self.lapse - self.lapse.c[0]:
            raise ArithmeticError("Обратная подстановка не воспроизводит геометрию")


def extend(series, order):
    """Choose zero for all unknown higher coefficients in one explicit witness."""
    return Jet(series.c + (0,) * (order - series.order))


@dataclass(frozen=True)
class Branch:
    gauge: Jet | None
    energy: Jet
    free_tail: tuple | None
    witness: Profiles


@dataclass(frozen=True)
class Reconstruction:
    status: str
    branches: tuple


def constraint(obs, seed):
    """Final coefficient of U as a quadratic in the first free coefficient of G."""
    k = obs.order - 1
    j = seed.order + 1
    g = extend(seed, k)
    diff = obs.total - obs.factor * obs.shell.weight(g)
    if diff.cut(k - 1) != obs.energy:
        return None
    q2, p2 = obs.shell.electric**2, obs.shell.magnetic**2
    linear = obs.factor * (q2 / g**2 - p2)
    # The derivative of W must vanish to at least k-j, otherwise the seed
    # would already have been determined more precisely by this observation.
    if any(linear.c[: k - j]) or 3 * j <= k:
        raise ArithmeticError("Недостаточная точность ветви")
    quadratic = -obs.factor.c[0] * q2 / g.c[0] ** 3 if 2 * j == k else sp.S.Zero
    return (diff.c[k], linear.c[k - j], quadratic)


def common_tails(rows):
    """Return None for an arbitrary coefficient, () for no common value."""
    a, b, c = rows[0]
    for d, e, f in rows[1:]:
        x, y, z = a - d, b - e, c - f
        if z:
            disc = y * y - 4 * x * z
            if disc < 0:
                return ()
            roots = {(-y + sign * sp.sqrt(disc)) / (2 * z) for sign in (1, -1)}
            break
        if y:
            roots = {-x / y}
            break
        if x:
            return ()
    else:
        return None
    return tuple(
        rational(r)
        for r in sorted(roots)
        if all(sp.expand(d - a + (e - b) * r + (f - c) * r**2) == 0 for d, e, f in rows)
    )


def complete(observations, seed):
    base = observations[0]
    rows = []
    for obs in observations:
        row = constraint(obs, seed)
        if row is None:
            return
        rows.append(row)
    roots = common_tails(rows)
    a, b, c = rows[0]
    for u in (sp.S.Zero,) if roots is None else roots:
        new_g = Jet(seed.c + (u,))
        new_v = Jet(base.energy.c + (a + b * u + c * u**2,))
        witness = Profiles(extend(new_g, base.order), extend(new_v, base.order))
        for obs in observations:
            obs.check(witness)
        if roots is None:
            yield Branch(seed, base.energy if b or c else new_v, rows[0], witness)
        else:
            yield Branch(new_g, new_v, None, witness)


def reconstruct(observations):
    """Intersect metric constraints in a common scalar coordinate. All jets have equal precision."""
    if not observations or len({(o.shell.dimension, o.order) for o in observations}) != 1:
        raise ValueError("Нужны наблюдения одной размерности и порядка")
    base = observations[0]
    if any(o.energy != base.energy for o in observations):
        return Reconstruction("INCOMPATIBLE", ())
    seeds = [o.branches[1] for o in observations if o.branches[1]]
    if not seeds:
        if any(o.total != base.total for o in observations):
            return Reconstruction("INCOMPATIBLE", ())
        witness = Profiles(Jet.constant(1, base.order), extend(base.total, base.order))
        for o in observations:
            o.check(witness)
        return Reconstruction("UNCONSTRAINED", (Branch(None, base.total, None, witness),))
    best = max(seeds, key=lambda pair: pair[0].order)
    branches = tuple(b for seed in best for b in complete(observations, seed))
    if not branches:
        return Reconstruction("INCOMPATIBLE", ())
    if len(branches) > 1:
        return Reconstruction("RECIPROCAL", branches)
    status = "UNIQUE" if branches[0].gauge.order >= base.order - 2 else "COINCIDENT"
    return Reconstruction(status, branches)
