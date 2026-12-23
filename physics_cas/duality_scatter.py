"""Independent Frobenius matching on the two normalized static intervals."""

from fractions import Fraction as Q

from mpmath.ctx_mp import MPContext

from .bridge_models import num
from .duality_maps import check


def convolve(u, v):
    out = [0] * (len(u) + len(v) - 1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            out[i + j] += a * b
    return out


def shifted(p, x, d):
    from math import comb

    return [
        sum(p[k] * comb(k, n) * x ** (k - n) * d**n for k in range(n, len(p)))
        for n in range(len(p))
    ]


class Patch:
    """No coordinate transformation or data from a partner is used in this solve."""

    def __init__(self, mode, mp):
        self.mp = mp

        def real(v):
            v = Q(v)
            return mp.mpf(v.numerator) / v.denominator

        q, lam, well, peak, branch = [
            real(mode[k]) for k in ("charge_squared", "lambda", "well", "peak", "eigenvalue")
        ]
        p = [-lam, 0, 1, -2, q]
        w = [mode["level"], -branch, 4 * q]

        def speed(y):
            return y * y * (1 - 2 * y + q * y * y) - lam

        def root(a, b):
            check(speed(a) < 0 < speed(b))
            for _ in range(4 * mp.dps):
                center = (a + b) / 2
                if speed(center) > 0:
                    b = center
                else:
                    a = center
            return (a + b) / 2

        lo, hi = root(mp.mpf(0), peak), root(well, peak)
        span = hi - lo
        # All four roots are real. Both endpoint series must reach past 1/2.
        outside = root(mp.mpf(0), mp.mpf(-2))
        inside = root(well, well + 2 / q)
        check(
            min(lo - outside, inside - hi) > mp.mpf("0.58") * span,
            "Радиус сходимости слишком мал для сшивки в середине",
        )
        self.bounds = (lo, hi)
        self.ends = []
        for start, d in [(lo, span), (hi, -span)]:
            # Local coordinate is inward from each horizon, between zero and one.
            speed_local = shifted(p, start, d)
            speed_local[0] = 0
            v = convolve(speed_local, shifted(w, start, d))
            vel = [s / span for s in speed_local[1:]]
            self.ends.append((vel[0], convolve(vel, vel), v))

    def outgoing(self, side, frequency, order):
        mp = self.mp
        k, kinetic, potential = self.ends[side]
        exponent = -mp.j * frequency / k
        terms = [mp.mpc(1)]
        for n in range(1, order + 1):
            m = n + exponent
            rhs = sum(
                (potential[j] - kinetic[j] * (m - j) * (m - mp.mpf(j) / 2)) * terms[n - j]
                for j in range(1, min(n, 6) + 1)
            )
            terms.append(rhs / (kinetic[0] * n * (n + 2 * exponent)))
        point = mp.mpf("0.5")
        value = mp.fsum(v * point**j for j, v in enumerate(terms))
        deriv = mp.fsum(v * point**j * (j + exponent) for j, v in enumerate(terms))
        return point**exponent * value, (-1) ** side * point ** (exponent - 1) * deriv

    def det(self, frequency, order):
        return wronskian(*(self.outgoing(s, frequency, order) for s in (0, 1)))

    def scatter(self, frequency, side, order):
        outgoing = self.outgoing(side, frequency, order)
        other = self.outgoing(1 - side, frequency, order)
        incoming = tuple(z.conjugate() for z in outgoing)
        return (
            -wronskian(incoming, other) / wronskian(outgoing, other),
            wronskian(incoming, outgoing) / wronskian(other, outgoing),
        )

    def resonance(self, seed, order):
        mp = self.mp
        # Secant iteration with independent seeds for the two equations.
        result = mp.findroot(
            lambda w: self.det(w, order),
            (seed, seed * mp.mpf("1.01")),
            tol=mp.mpf("1e-32"),
            maxsteps=30,
            verify=False,
        )
        check(
            result.real > 0 > result.imag and abs(self.det(result, order)) < mp.mpf("1e-24"),
            "Не удалось подтвердить численный нуль вронскиана",
        )
        return result


def wronskian(a, b):
    return a[0] * b[1] - a[1] * b[0]


def probe(row, spec):
    check("blind" in row, "Численная сшивка реализована для рациональных пар")
    check(set(spec) == {"pairs", "branch", "frequencies", "seeds"})
    mp = MPContext()
    mp.dps = 65

    def number(s):
        value = num(s)
        return mp.mpf(value.numerator) / value.denominator

    def fmt(v):
        return mp.nstr(v, 16)

    def pair(v):
        return [fmt(v.real), fmt(v.imag)]

    one, two = Patch(row["source"], mp), Patch(row["target"], mp)
    scale = number(row["frequency_ratio"])
    grid = spec["frequencies"]
    check(isinstance(grid, list) and 1 <= len(grid) <= 8)
    rows = []
    for v in grid:
        w = number(v)
        check(w > 0)
        r, t = one.scatter(w, 0, 160)
        rr, tt = two.scatter(w / scale, 1, 160)
        alt = two.scatter(w, 1, 160)
        check(
            max(abs(r - rr), abs(t - tt), abs(abs(r) ** 2 + abs(t) ** 2 - 1)) < mp.mpf("1e-20"),
            "Неустойчивое численное сравнение",
        )
        rows.append(
            {
                "source": v,
                "target": fmt(w / scale),
                "R": pair(r),
                "T": pair(t),
                "source_probability": fmt(abs(t) ** 2),
                "target_probability": fmt(abs(tt) ** 2),
                "unscaled_probability": fmt(abs(alt[1]) ** 2),
            }
        )
    raw = spec["seeds"]
    check(
        isinstance(raw, list)
        and len(raw) == 2
        and all(isinstance(v, list) and len(v) == 2 for v in raw)
    )
    seeds = [mp.mpc(*map(number, v)) for v in raw]
    resonances = []
    for order in (90, 160):
        s = one.resonance(seeds[0], order)
        u = two.resonance(seeds[1], order)
        check(abs(s - scale * u) < mp.mpf("1e-15"), "Численные корни не совпали после переноса")
        resonances.append({"order": order, "source": pair(s), "target": pair(u)})
    check(
        resonances[0]["source"] == resonances[1]["source"]
        and resonances[0]["target"] == resonances[1]["target"],
        "Увеличение порядка изменило корень",
    )
    return {
        "horizons": [list(map(fmt, p.bounds)) for p in (one, two)],
        "scattering": rows,
        "resonances": resonances,
        "scope": "numerical comparison only, no certified root count",
    }
