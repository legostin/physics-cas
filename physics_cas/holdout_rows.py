"""Freeze clock laws before inspecting later data. Errors stay in the published orientation."""

from dataclasses import dataclass
from fractions import Fraction as Q

from .expressions import symbols
from .holdout_wave import Band, Scale, Wave, check, cover
from .levels_models import number


@dataclass(frozen=True)
class Reading:
    l: Q
    r: Q
    y: Q
    sigma: Q
    rounding: Q
    inverse: bool

    @classmethod
    def load(cls, row):
        check(isinstance(row, list) and len(row) in (4, 5, 6))
        l, r, y, sigma = map(number, row[:4])
        pad = number(row[4]) if len(row) >= 5 else Q(0)
        inverse = row[5] if len(row) == 6 else False
        check(l <= r and sigma > 0 and pad >= 0 and isinstance(inverse, bool))
        return cls(l, r, y, sigma, pad, inverse)

    def gate(self, k):
        return Band(self.y, self.y).expand(k * self.sigma + self.rounding)

    def convert(self, scale, k):
        return scale.convert(self.gate(k), inverse=self.inverse, back=True)


@dataclass(frozen=True)
class Problem:
    models: dict
    scale: Scale
    levels: tuple
    primary: Q
    series: dict
    tolerance: Q

    @classmethod
    def load(cls, spec):
        check(
            isinstance(spec, dict)
            and {"models", "levels", "primary"}
            <= spec.keys()
            <= {"models", "levels", "primary", "scale", "tolerance", "series"}
        )
        names = spec["models"]
        check(isinstance(names, dict) and 1 <= len(names) <= 16)
        symbols(list(names))
        models = {name: Wave.load(v) for name, v in sorted(names.items())}
        s = spec.get("scale")
        scale = Scale.load(s) if "scale" in spec else Scale(Q(1), Q(1))
        check(isinstance(spec["levels"], list) and 1 <= len(spec["levels"]) <= 8)
        levels = tuple(map(number, spec["levels"]))
        p = number(spec["primary"])
        check(levels == tuple(sorted(set(levels))) and levels[0] >= 0 and p in levels)
        tol = number(spec.get("tolerance", "1/1000000"))
        check(0 < tol <= 1)
        data = spec.get("series", {})
        check(isinstance(data, dict) and len(data) <= 64 and ("series" not in spec or data))
        symbols(list(data))
        series = {}
        work = 0
        for label, table in sorted(data.items()):
            check(isinstance(table, dict) and 1 <= len(table) <= 256)
            symbols(list(table))
            rows = {k: Reading.load(v) for k, v in sorted(table.items())}
            for row in rows.values():
                check(not row.inverse or s is not None, "Укажите шкалу прямого отношения")
                row.convert(scale, levels[-1])
            series[label] = rows
            work += len(rows) * len(models)
        check(work <= 4096, "Разбейте измерения на несколько серий")
        return cls(models, scale, levels, p, series, tol)


def fixed(w, scale, row, levels, tolerance):
    reach = cover(w, row.l, row.r, tolerance)
    outer = scale.convert(reach.outer, inverse=row.inverse)
    low = scale.convert(reach.at_a, inverse=row.inverse)
    high = scale.convert(reach.at_b, inverse=row.inverse)
    if row.inverse:
        low, high = high, low
    # Outer lower bound via the range. The two actual point enclosures
    # give a sufficient upper witness by continuity, even if they overlap.
    d = max(Q(0), outer.low - row.y, row.y - outer.high)
    u = max(Q(0), low.high - row.y, row.y - high.low)
    check(u >= d)
    k0 = max(Q(0), d - row.rounding) / row.sigma
    k1 = max(Q(0), u - row.rounding) / row.sigma
    return {
        "forward": reach.record(),
        "native": outer.record(),
        "required": [str(k0), str(k1)],
        "levels": {
            str(k): {
                "gap": str(row.gate(k).gap(outer)),
                "status": "refuted" if k < k0 else "possible" if k >= k1 else "unresolved",
            }
            for k in levels
        },
    }


def assess(w, p, rows):
    checks = {k: fixed(w, p.scale, row, p.levels, p.tolerance) for k, row in rows.items()}
    required = [max(Q(r["required"][i]) for r in checks.values()) for i in (0, 1)]
    levels = {}
    for k in p.levels:
        rejections = []
        unresolved = []
        for name, r in checks.items():
            s = r["levels"][str(k)]["status"]
            if s == "refuted":
                rejections.append(name)
            if s == "unresolved":
                unresolved.append(name)
        levels[str(k)] = {
            "calibration": calibration(w, p, rows, checks, k),
            "rejected": rejections,
            "unresolved": unresolved,
            "status": "refuted" if rejections else "unresolved" if unresolved else "possible",
        }
    return {
        "rows": checks,
        "required": list(map(str, required)),
        "levels": levels,
        "status": levels[str(p.primary)]["status"],
    }


def calibration(w, p, rows, fixed_rows, k):
    """Allow a shared additive shift. Project necessary corrections to the slope too."""
    upper, lower, inside, outside = {}, {}, {}, {}
    for name, row in rows.items():
        band = row.convert(p.scale, k)
        f = fixed_rows[name]["forward"]
        a, b = map(Q, f["outer"])
        lower[name], upper[name] = band.low - b, band.high - a
        inside[name] = band.low - Q(f["maximum_sample"][1])
        outside[name] = band.high - Q(f["minimum_sample"][2])
    i, j = max(lower, key=lower.get), min(upper, key=upper.get)
    result = {"lower": str(lower[i]), "upper": str(upper[j]), "binding": [i, j]}
    if lower[i] > upper[j]:
        result.update(status="refuted", gap=str(lower[i] - upper[j]))
    elif max(inside.values()) <= min(outside.values()):
        result.update(
            status="possible", shift=str((max(inside.values()) + min(outside.values())) / 2)
        )
    else:
        result["status"] = "unresolved"
    lo = hi = None
    for i, s in rows.items():
        for j, t in rows.items():
            if s.r >= t.l:
                continue
            a, b = lower[j] - upper[i], upper[j] - lower[i]
            u = w.drift + a / ((t.r - s.l) if a >= 0 else (t.l - s.r))
            v = w.drift + b / ((t.l - s.r) if b >= 0 else (t.r - s.l))
            if lo is None or u > lo[0]:
                lo = (u, i, j)
            if hi is None or v < hi[0]:
                hi = (v, i, j)
    if lo is not None:
        result["necessary_drift"] = {
            "lower": str(lo[0]),
            "upper": str(hi[0]),
            "from_lower": list(lo[1:]),
            "from_upper": list(hi[1:]),
        }
    return result
