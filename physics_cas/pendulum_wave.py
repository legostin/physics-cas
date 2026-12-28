"""A harmonic fast coordinate and a drifting angle with a periodic readout."""

from dataclasses import dataclass
from fractions import Fraction as Q

from .casimir_shells import check
from .evolve_model import root
from .holdout_wave import rounded
from .levels_models import number
from .mixing_cover import TAU_HI, TAU_LO
from .mixing_wave import field, norm2, quadratures
from .tone_data import trig


def radians(angle):
    """Reduce turns before evaluation. Add the error of the radian conversion."""
    turns = angle / TAU_LO
    c, s, e = trig(turns % 1)
    return c, s, e + abs(turns) * (TAU_HI - TAU_LO)


@dataclass(frozen=True)
class Wave:
    reference: Q
    offset: Q
    drift: Q
    amplitude: tuple
    slow: tuple
    period: Q
    radius: Q

    @classmethod
    def parse(cls, t, period, radius):
        check(isinstance(t, dict) and t.keys() == {"reference", "offset", "drift", "fast", "slow"})
        r, a, b = (number(t[k]) for k in ("reference", "offset", "drift"))
        fast, slow = map(quadratures, (t["fast"], t["slow"]))
        check(period > 0 and radius > 0 and norm2(fast) > 0)
        return cls(r, a, b, fast, slow, period, radius)

    @classmethod
    def load(cls, rec):
        return cls.parse(rec["initial"], Q(rec["period"]), Q(rec["radius"]))

    def record(self):
        return {
            "initial": {
                "reference": str(self.reference),
                "offset": str(self.offset),
                "drift": str(self.drift),
                "fast": list(map(str, self.amplitude)),
                "slow": list(map(str, self.slow)),
            },
            "period": str(self.period),
            "radius": str(self.radius),
        }

    @property
    def curvature(self):
        a = root(norm2(self.amplitude)).hi
        return a * self.radius * (TAU_HI / self.period + abs(self.slow[1]) / self.radius) ** 2

    def point(self, t):
        dt = t - self.reference
        x, e = field(self.amplitude, dt / self.period)
        y = self.slow[0] + dt * self.slow[1]
        _, s, d = radians(y / self.radius)
        value = self.offset + self.drift * dt + x * self.radius * s
        return rounded(value, self.radius * (e + abs(x) * d))
