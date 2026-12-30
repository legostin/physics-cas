"""Numerical diagnostics for the two-operator reference potential."""

from functools import cached_property, lru_cache, partial
from math import exp, isfinite

import numpy as np

from . import barrier_model as model
from .stationary import Family, magnitude, require
from .stationary_work import work


def fmt(q, digits=9):
    require(isfinite(q), "Нечисловой результат")
    return format(float(q), f".{digits}g")


def pack(v, digits=9):
    return [fmt(x, digits) for x in v]


class Branch:
    def __init__(self, evaluate):
        self.family = Family(evaluate, model.VOLUME)
        self.m = self.family.at(model.MINIMUM, [0.0, 0.0], 0)
        self.s = self.family.at(model.saddle_guess(), [0.0, 0.0], 1)
        self.energy = self.m.energy.value
        self.height = self.s.energy.value - self.energy
        require(min(self.energy, self.height) > 0, "Исходное решение не воспроизведено")

    def point(self, z):
        periods, shears = model.physical(z.y)
        return {
            "periods": pack(periods, 10),
            "shears": pack(shears, 8),
            "volume": fmt(exp(z.coordinate - self.m.coordinate)),
            "energy": fmt(z.energy.value / self.energy),
            "transverse_min": fmt(z.transverse, 7),
            "wall_curvature": fmt(z.spectator, 7),
        }

    def reference(self):
        m, s = self.m, self.s
        lin = [(q.value - p.value) / self.height for p, q in zip(m.terms, s.terms, strict=True)]
        h = (s.response() - m.response()) / self.height / np.outer(model.SCALES, model.SCALES)
        return {
            "minimum": self.point(m),
            "saddle": self.point(s),
            "height": fmt(self.height, 10),
            "minimum_value": fmt(self.energy, 10),
            "relative": fmt(self.height / self.energy, 10),
            "curvatures": pack([m.curvature, s.curvature], 8),
            "linear": pack(np.array(lin) / model.SCALES),
            "quadratic": [pack(row) for row in h],
        }

    @cached_property
    def ends(self):
        return tuple(self.family.fold(self.m, self.s, q, 8) for q in np.eye(2))

    @cached_property
    def axes(self):
        return np.array([p.t for p in self.ends])

    def direction(self, w):
        return self.axes * np.array([1.0 - w, w])

    def collision(self, w, samples):
        return self.family.fold(self.m, self.s, self.direction(w), samples)

    def local(self, bulk, wall, order):
        delta = np.array([bulk, wall]) / model.SCALES
        m = self.family.at(self.m.y, delta, 0)
        s = self.family.at(self.s.y, delta, 1)
        change = np.array(work(self.family, self.m, self.s, delta, order)) / self.height
        direct = (s.energy.value - m.energy.value) / self.height - 1
        require(abs(direct - change[3]) < 2e-9, "Расхождение с прямой разностью")
        require(s.energy.value > m.energy.value > 0, "Сместилась ветвь")
        return {
            "status": "pair",
            "response": dict(zip(("bulk", "wall", "mixed", "total"), pack(change, 8), strict=True)),
            "minimum": self.point(m),
            "saddle": self.point(s),
            "curvature_ratio": fmt(m.curvature / self.m.curvature, 8),
            "height_ratio": fmt(1 + change[3]),
        }

    def summary(self, w, f):
        d = self.direction(w)
        diff = self.axes * np.array([-1.0, 1.0])
        bend, shift = self.family.bend(f, d, diff)
        return {
            "share": fmt(w),
            "threshold": fmt(f.t, 9),
            "slope": fmt(float(round(f.derivative(diff), 8)) + 0.0, 6),
            "bend": fmt(bend, 6),
            "dlog_volume": fmt(shift, 6),
            "volume": fmt(exp(f.point.coordinate - self.m.coordinate)),
            "at": pack(f.point.controls * model.SCALES),
            "transverse_min": fmt(f.point.transverse, 7),
            "wall_curvature": fmt(f.point.spectator, 7),
        }

    def trace(self, w, samples):
        f = self.collision(w, samples)
        path = []
        for j, u in enumerate(f.branch):
            p = u.point
            require(p.energy.value > 0, "Неположительная энергия")
            path.append(
                {
                    "index": j,
                    "relative": fmt(u.t),
                    "dt": fmt(u.slope, 6),
                    "volume": fmt(exp(p.coordinate - self.m.coordinate)),
                    "energy": fmt(p.energy.value / self.energy),
                    "transverse_min": fmt(p.transverse, 7),
                    "wall_curvature": fmt(p.spectator, 7),
                }
            )
        observed = []
        m, s = self.m, self.s
        for t in (0.1, 0.25, 0.5, 0.75, 0.9, 0.99, 0.999, 0.9999):
            c = t * f.point.controls
            m = self.family.at(m.y, c, 0)
            s = self.family.at(s.y, c, 1)
            b = (s.energy.value - m.energy.value) / self.height
            require(
                0 < m.energy.value < s.energy.value and m.coordinate < s.coordinate,
                "Пара стационарных точек не прослеживается",
            )
            observed.append(
                {
                    "relative": fmt(t),
                    "height": fmt(b, 4 if t > 0.99 else 6),
                    "amplitude": fmt(b / (1 - t) ** 1.5, 4 if t > 0.99 else 6),
                    "volumes": pack([exp(z.coordinate - self.m.coordinate) for z in (m, s)]),
                }
            )
        require(max(magnitude(z.y - f.point.y) for z in (m, s)) < 0.005, "Концы ветви не сходятся")
        return {
            "status": "fold",
            "axes": pack(self.axes * model.SCALES),
            "fold": self.summary(w, f),
            "merger": self.point(f.point),
            "forcing": fmt(f.forcing, 8),
            "cubic": fmt(f.cubic, 7),
            "normal_amplitude": fmt(f.normal_form * f.t**1.5 / self.height, 7),
            "trace": path,
            "pairs": observed,
        }

    def survey(self, divisions, samples):
        rows = []
        for k in range(divisions + 1):
            w = k / divisions
            rows.append(self.summary(w, self.collision(w, samples)))
        difference = self.axes * np.array([-1.0, 1.0])
        require(
            all(float(t["bend"]) > 0 for t in rows), "Нужно проверить дополнительные экстремумы"
        )
        require(float(rows[0]["slope"]) < 0 < float(rows[-1]["slope"]), "Минимум не выделен")
        w = 0.5
        for _ in range(8):
            f = self.collision(w, samples)
            slope = f.derivative(difference)
            if abs(slope) < 1e-10:
                break
            bend, _ = self.family.bend(f, self.direction(w), difference)
            require(bend > 0, "Нужно уточнить форму границы")
            w -= slope / bend
            require(0 < w < 1, "Точка вышла за диапазон смеси")
        else:
            raise ValueError("Не найден минимум на вычисленной кривой")
        least = self.summary(w, f)
        # Save the stopping tolerance, not the sign of roundoff at the root.
        del least["slope"]
        least["absolute_slope_below"] = "1e-10"
        require(
            f.t <= min(float(t["threshold"]) for t in rows) + 1e-9, "Есть меньший порог в выборке"
        )
        return {
            "status": "sampled",
            "axes": pack(self.axes * model.SCALES),
            "curve": rows,
            "candidate": least,
        }

    def fixed_shape_path(self, w):
        """All corrections now evaluated on the same relaxed reference profile."""
        m, s = self.m, self.s
        width = s.coordinate - m.coordinate

        @lru_cache(maxsize=256)
        def slopes(x):
            p, t = self.family.profile(
                (1 - x) * m.y + x * s.y, m.controls, m.coordinate + x * width
            )
            require(max(p.slopes) < 0, "Нарушено условие знака")
            return t, -p.slopes

        def peak(d):
            def pressure_ratio(x):
                a, b = slopes(x)
                return a / (b @ d)

            samples = np.linspace(0.0, 1.0, 33)
            points = np.array([pressure_ratio(x) for x in samples])
            i = int(points.argmax())
            require(
                0 < i < 32
                and np.all(np.diff(points[: i + 1]) > 0)
                and np.all(np.diff(points[i:]) < 0),
                "Нужно проверить другие максимумы",
            )
            lo, hi = samples[i - 1], samples[i + 1]

            # Solve the derivative equation; avoid locating a maximum by
            # subtracting nearly equal heights all the way down to roundoff.
            def derivative(x, h=1e-4):
                return (
                    pressure_ratio(x - 2 * h)
                    - pressure_ratio(x + 2 * h)
                    + 8 * (pressure_ratio(x + h) - pressure_ratio(x - h))
                ) / (12 * h)

            require(derivative(lo) > 0 > derivative(hi), "Не удалось выделить максимум")
            for _ in range(22):
                x = (lo + hi) / 2
                if derivative(x) > 0:
                    lo = x
                else:
                    hi = x
            x = (lo + hi) / 2
            return pressure_ratio(x), exp(width * x)

        t, u = peak([1.0, 0.0])
        q, v = peak([0.0, 1.0])
        y, r = peak([(1 - w) * t, w * q])
        return {
            "status": "profile",
            "axes": pack(np.array([t, q]) * model.SCALES),
            "peaks": pack([u, v], 6),
            "threshold": fmt(y, 9),
            "volume": fmt(r, 6),
        }


@lru_cache(maxsize=4)
def build(order):
    return Branch(partial(model.pieces, order=order))
