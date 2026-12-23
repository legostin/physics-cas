"""Coupled radial solve in the unsymmetrized KI variables A, Omega/r.

The numerical solver never receives eigenvectors or a scalar transmission.
"""

from fractions import Fraction as Q

from mpmath.ctx_mp import MPContext

from .bridge_models import num
from .channels_inverse import check
from .duality_scatter import convolve, shifted


def decimal(mp, q):
    p = Q(q)
    return mp.mpf(p.numerator) / p.denominator


class Coupled:
    def __init__(self, mp, charge, lam):
        self.mp = mp
        self.q = q = decimal(mp, charge)
        self.e = mp.sqrt(q)
        self.lam = lam = decimal(mp, lam)
        self.p = [-lam, 0, 1, -2, q]

        def f(x):
            return x * x * (1 - 2 * x + q * x * x) - lam

        def zero(a, b):
            check(f(a) < 0 < f(b), "Нужны простые горизонты")
            for _ in range(mp.dps * 4):
                u = (a + b) / 2
                if f(u) > 0:
                    b = u
                else:
                    a = u
            return (a + b) / 2

        m = (3 + mp.sqrt(9 - 8 * q)) / (4 * q)
        h = m / (3 * m - 1)
        lo, hi = zero(mp.zero, h), zero(m, h)
        outer, inner = zero(mp.zero, -mp.mpf(2)), zero(m, m + 2 / q)
        self.span = d = hi - lo
        check(min(lo - outer, inner - hi) > mp.mpf("0.58") * d, "Недостаточный радиус сходимости")
        self.ends = []
        for origin, dx in ((lo, d), (hi, -d)):
            v = shifted(self.p, origin, dx)
            v[0] = mp.zero
            k = [y / d for y in v[1:]]
            self.ends.append((origin, dx, v, k[0], convolve(k, k)))

    def series(self, side, w2, freq, order):
        mp = self.mp
        origin, dx, p, k, kinetic = self.ends[side]
        rho = -mp.j * freq / k
        # KI equations (3.5a,b). The metric field is divided by r but
        # not by its flux normalization, so the two couplings differ.
        mats = (
            [w2 + 2, 0, 4 * self.q],
            [0, w2 * self.e, 0],
            [0, 4 * self.e, 0],
            [w2 + 2, -6, 4 * self.q],
        )
        blocks = [convolve(p, shifted(poly, origin, dx)) for poly in mats]
        single = w2 == 0
        initial = (mp.one,) if single else (mp.one, mp.zero, mp.zero, mp.one)
        terms = [initial]
        value = list(initial)
        deriv = [v * rho for v in initial]
        for n in range(1, order + 1):
            m = n + rho
            a = b = c = d = 0
            for j in range(1, min(n, 6) + 1):
                z = kinetic[j] * (m - j) * (m - mp.mpf(j) / 2)
                u = blocks[0][j] - z
                prev = terms[-j]
                if single:
                    a += u * prev[0]
                    continue
                v = blocks[1][j]
                r = blocks[2][j]
                s = blocks[3][j] - z
                i0, i1, i2, i3 = prev
                a += u * i0 + v * i2
                b += u * i1 + v * i3
                c += r * i0 + s * i2
                d += r * i1 + s * i3
            den = kinetic[0] * n * (n + 2 * rho)
            row = tuple(v / den for v in ((a,) if single else (a, b, c, d)))
            terms.append(row)
            for j, v in enumerate(row):
                y = mp.ldexp(v.real, -n) + mp.j * mp.ldexp(v.imag, -n)
                value[j] += y
                deriv[j] += m * y
        phase = mp.mpf("0.5") ** rho
        size = 1 if single else 2
        return mp.matrix(
            [[phase * value[i * size + j] for j in range(size)] for i in range(size)]
            + [
                [(-1) ** side * 2 * phase * deriv[i * size + j] for j in range(size)]
                for i in range(size)
            ]
        )

    def solve(self, ell, freq, order):
        mp = self.mp
        w2 = (ell - 1) * (ell + 2)
        left, right = [self.series(side, w2, freq, order) for side in (0, 1)]
        n = left.cols
        # Incoming at x_cosmological, outgoing into the event horizon.
        full = mp.matrix(
            [
                [left[i, j] for j in range(n)] + [-right[i, j] for j in range(n)]
                for i in range(2 * n)
            ]
        )
        both = -(full**-1) * left.conjugate()
        norm = [1, mp.sqrt(w2) / 2]
        amplitudes = [
            mp.matrix([[both[off + i, j] * norm[i] / norm[j] for j in range(n)] for i in range(n)])
            for off in (0, n)
        ]
        r, t = amplitudes
        err = mp.norm(r.H * r + t.H * t - mp.eye(n))
        check(err < mp.mpf("1e-13"), "Не сошёлся баланс потоков")
        return [mp.fsum(abs(t[i, j]) ** 2 for i in range(n)) for j in range(n)], (
            abs(t[0, 1]) ** 2 if n == 2 else mp.zero
        )


def measurements(mp, row, units, freq, order, control):
    single_pair = units["patches"][0]["name"] == "left"
    patches = {}
    powers = {}
    conversion = {}
    for i, item in enumerate(units["patches"]):
        name = item["name"]
        mode = row["target"] if name == "right" else row["source"]
        ell = mode["ell"] if single_pair else i + 1
        q = mode["charge_squared"]
        if control and not single_pair:
            q = "2575/2601"
        key = q, mode["lambda"]
        if key not in patches:
            patches[key] = Coupled(mp, *key)
        rate = decimal(mp, item["rate"])
        if control and name == "right":
            rate = 1 if rate != 1 else 2
        total, cross = patches[key].solve(ell, rate * freq, order)
        powers.update({name + "." + k: v for k, v in zip("ab", total)})
        conversion[name] = cross
    return powers, conversion


def probe(row, units, power, raw):
    check(isinstance(raw, dict) and set(raw) == {"frequencies", "control"})
    grid = raw["frequencies"]
    check(isinstance(grid, list) and 1 <= len(grid) <= 4 and type(raw["control"]) is bool)
    check(len(units["patches"]) <= 12)
    mp = MPContext()
    mp.dps = 65

    def fmt(y):
        return mp.nstr(y, 26)

    def table(d):
        return {k: fmt(v) for k, v in d.items()}

    def compare(p):
        return {
            k: mp.fsum(decimal(mp, a) * p[j] for j, a in data["coefficients"].items())
            for k, data in power["targets"].items()
        }

    results = []
    for f in grid:
        freq = decimal(mp, num(f))
        check(freq > 0)
        first, _ = measurements(mp, row, units, freq, 112, False)
        observed, converted = measurements(mp, row, units, freq, 176, False)
        check(
            max(abs(v - observed[k]) for k, v in first.items()) < mp.mpf("1e-12"),
            "Увеличьте точность численной сшивки",
        )
        predicted = compare(observed)
        check(
            max(abs(v - observed[k]) for k, v in predicted.items()) < mp.mpf("1e-17"),
            "Численная сшивка не подтвердила прогноз",
        )
        given = units["known"]
        case = {
            "frequency": f,
            "given": table({k: observed[k] for k in given}),
            "test": table({k: observed[k] for k in predicted}),
            "predicted": table(predicted),
            "conversion": table(converted),
            "orders": [112, 176],
        }
        if raw["control"]:
            other, _ = measurements(mp, row, units, freq, 176, True)
            estimate = compare(other)
            change = (
                "q=2575/2601"
                if "left.a" not in given
                else ("same_frequency" if row["t"] != "1" else "double_frequency")
            )
            case["control"] = {
                "change": change,
                "measured": table(other),
                "predicted": table(estimate),
                "max_error": fmt(max(abs(other[k] - v) for k, v in estimate.items())),
            }
        results.append(case)
    return results
