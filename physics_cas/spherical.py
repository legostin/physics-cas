"""Direct and inverse local problems for a static spherical Einstein–Maxwell–scalar system."""

from dataclasses import dataclass

from .taylor import Jet, rational, solve


@dataclass(frozen=True)
class Shell:
    dimension: int
    radius: object
    electric: object
    magnetic: object

    def __post_init__(self):
        if type(self.dimension) is not int or self.dimension < 4:
            raise ValueError("Нужна целая размерность от четырёх")
        for key in ("radius", "electric", "magnetic"):
            object.__setattr__(self, key, rational(getattr(self, key)))
        if self.radius <= 0:
            raise ValueError("Нужен положительный площадной радиус")
        if self.dimension != 4 and self.magnetic:
            raise ValueError("Сферический магнитный заряд поддержан только при D=4")

    @property
    def n(self):
        return self.dimension - 2

    def weight(self, gauge):
        return self.electric**2 / gauge + self.magnetic**2 * gauge


@dataclass(frozen=True)
class Solution:
    norm: Jet
    lapse: Jet
    scalar: Jet
    electric: Jet
    field2: Jet
    clock: Jet

    def describe(self):
        return {key: val.strings() for key, val in vars(self).items()}


def integrate(shell, norm, slope, profiles, order):
    """Use the conserved electric flux. Metric is -N exp(2h) dt² + dr²/N + r² dΩ²."""
    if rational(norm) <= 0:
        raise ValueError("Требуется статическая область с N > 0")
    if profiles.gauge.order < order or profiles.energy.order < order:
        raise ValueError("Недостаточно коэффициентов действия")
    n = shell.n
    w = shell.weight(profiles.gauge)
    dw = w.derivative()
    V = profiles.energy
    dV = V.derivative()

    def rhs(z, N, h, s, u, clock):
        r = shell.radius + z
        area2 = r ** (2 * n)
        dh = r * u**2 / n
        rho = N * u**2 / 2 + V.at(s) + w.at(s) / (2 * area2)
        dN = (n - 1) * (1 - N) / r - 2 * r * rho / n
        force = dV.at(s) + dw.at(s) / (2 * area2)
        du = (force - (dN + N * (dh + n / r)) * u) / N
        return dN, dh, u, du, 2 * dh * clock

    N, h, s, _u, exp2h = solve(rhs, [norm, 0, 0, slope, 1], order)
    r = Jet.coordinate(shell.radius, order)
    E = shell.electric / (r**n * profiles.gauge.at(s))
    F2 = 2 * ((shell.magnetic / r**n) ** 2 - E**2)
    result = Solution(N, h, s, E, F2, N * exp2h / norm)
    residuals(shell, result, profiles)
    return result


def einstein(n, r, N, h):
    """Three independent mixed components, directly from the metric."""
    dn, dh = N.derivative(), h.derivative()
    tt = n * (dn - (n - 1) * (1 - N) / r) / (2 * r)
    rr = tt + n * N * dh / r
    angular = (
        dn.derivative() / 2
        + N * (dh.derivative() + dh**2)
        + 3 * dn * dh / 2
        + (n - 1) * (dn + N * dh) / r
        - (n - 1) * (n - 2) * (1 - N) / (2 * r**2)
    )
    return tt, rr, angular


def residuals(shell, result, profiles):
    """Check also the angular equation omitted by the first-order evolution."""
    n = shell.n
    N, h, s = result.norm, result.lapse, result.scalar
    r = Jet.coordinate(shell.radius, N.order)
    u = s.derivative()
    tt, rr, angular = einstein(n, r, N, h)
    G, V = profiles.gauge.at(s), profiles.energy.at(s)
    E = result.electric
    A = G * (E**2 + (shell.magnetic / r**n) ** 2) / 2
    X = N * u**2 / 2
    box = N * u.derivative() + (N.derivative() + N * (h.derivative() + n / r)) * u
    checks = {
        "tt": tt + X + V + A,
        "rr": rr - X + V + A,
        "angular": angular + X + V - A,
        "electric": r**n * G * E - shell.electric,
        "scalar": box
        - profiles.energy.derivative().at(s)
        - profiles.gauge.derivative().at(s) * result.field2 / 4,
        "clock": result.clock.derivative() * N
        - result.clock * (N.derivative() + 2 * N * h.derivative()),
    }
    for label, check in checks.items():
        if check.first is not None:
            raise ArithmeticError(f"Ненулевой остаток {label} при степени {check.first}")
    return {key: v.order for key, v in checks.items()}
