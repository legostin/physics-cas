"""Compile noisy experiments into shared error equations for both action orders."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt

import sympy as sp

from .drive_fit import best, groups, old, response
from .drive_models import check, read
from .enclose_linear import SCALE, System, ceil

U, V, W, B, D, J, P, T, H, R = sp.symbols("U V W B D J P T H R")
HIDDEN = (U, V, W, B, D, J, P, T, H, R)
VISIBLE = (U, V, W, R)
I = sp.eye(2)


def sqrt_bounds(x):
    check(x >= 0)
    v = isqrt(int(sp.floor(x * SCALE**2)))
    a = sp.Rational(v, SCALE)
    return a, a if a * a == x else sp.Rational(v + 1, SCALE)


@dataclass
class Campaign:
    p: object
    missing: dict
    noises: list
    rows: dict

    @classmethod
    def read(cls, spec):
        check(
            set(spec)
            <= {
                "channels",
                "samples",
                "error",
                "runs",
                "strength",
                "filters",
                "data",
                "probes",
                "opened",
                "denominator",
            }
        )
        check(isinstance(spec.get("data"), dict))
        data = {}
        missing = {}
        for label, values in spec["data"].items():
            check(isinstance(values, list) and all(isinstance(row, list) for row in values))
            missing[label] = {i for i, x in enumerate(v for row in values for v in row) if x == "?"}
            data[label] = [["0" if v == "?" else v for v in row] for row in values]
        setup = {k: v for k, v in spec.items() if k not in ("probes", "opened", "denominator")}
        p = read(setup | {"data": data})
        check(
            p.size == 2 and len(p.devices) == len(p.data), "Нужны два канала и записи всех запусков"
        )
        noises = []
        series = {}
        for d in p.devices:
            channels = []
            for j, taps in enumerate(p.filters):
                vals = p.data[d.label][j::2]
                delay = next(i for i, tap in enumerate(taps) if tap)
                check(
                    all(abs(v) <= p.error for v in vals[:delay]),
                    "Запись до конца задержки несовместима с нулевой предысторией",
                )
                f = taps[delay:]
                x = []
                for t, y in enumerate(vals[delay:]):
                    if 2 * (t + delay) + j in missing[d.label]:
                        # Keep the unknown sample symbolic. Drop only equations
                        # where this unbounded value survives after elimination.
                        raw = sp.Dummy("gap")
                    else:
                        e = sp.Dummy("error")
                        noises.append(e)
                        raw = sp.Rational(y) + sp.Rational(p.error) * e
                    correction = sum(g * x[t - i] for i, g in enumerate(f[1 : t + 1], 1))
                    x.append((raw - correction) / f[0])
                channels.append(x)
            series[d.label] = [sp.Matrix(row) for row in zip(*channels)]
        return cls(p, missing, noises, series)

    def equations(self, hidden):
        unknowns = HIDDEN if hidden else VISIBLE
        operators = [I, sp.Matrix([[U, W], [W, V]])]
        if hidden:
            operators.extend([sp.Matrix([[B, J], [J, D]]), sp.Matrix([[P, H], [H, T]]), R * I])
        else:
            operators.append(R * I)
        equations = []
        allowed = set(unknowns) | set(self.noises)
        for ds in groups(self.p.devices).values():
            direction = [q for d in ds for q in d.direction]
            pivot = max(range(len(direction)), key=lambda j: abs(direction[j]))
            for t in range(1, len(self.rows[ds[0].label])):
                values = []
                for device in ds:
                    samples = self.rows[device.label]
                    out = sum(
                        (op * samples[t - k] for k, op in enumerate(operators[: t + 1])),
                        sp.zeros(2, 1),
                    )
                    values.extend(out)
                # F y = q d. Each time and each group has its own nuisance q.
                # If the pivot is missing, retain other pairs where possible.
                usable = [i for i, a in enumerate(values) if a.free_symbols <= allowed]
                piv = (
                    pivot
                    if pivot in usable
                    else max(usable, key=lambda j: abs(direction[j]), default=None)
                )
                for i in usable:
                    if not direction[i]:
                        equations.append(values[i])
                    elif i != piv:
                        equations.append(values[i] - direction[i] / direction[piv] * values[piv])
        return System.compile(unknowns, equations, self.noises)

    def assess(self, model, saved=None):
        moments = model.moments(self.p.samples)
        groups_fit = {}
        for g, ds in groups(self.p.devices).items():
            rows = []
            base = []
            for d in ds:
                y = self.p.data[d.label]
                for i, row in enumerate(response(self.p, moments, d)):
                    if i not in self.missing[d.label]:
                        rows.append(row)
                        base.append(row[0] * self.p.strength - y[i])
            if not rows:
                continue
            rec = best(tuple(base), list(zip(*rows, strict=True)), {0}, old(saved, g))
            if Q(rec["distance"]) > self.p.error:
                return None
            groups_fit[g] = rec
        return groups_fit


def tighten(system, first):
    # P-T = rho (U-V), H = rho W. Add two valid inequalities
    # centered at the midpoint of the current range of rho.
    lo, hi = map(sp.Rational, first["ranges"]["R"])
    if hi <= 0:
        return None, None
    l = sqrt_bounds(max(lo, 0))[0]
    h = sqrt_bounds(hi)[1]
    r = (l + h) / 2
    w = system.combination(first, [0, 0, 1] + [0] * 7)
    diff = system.combination(first, [1, -1] + [0] * 8)
    scale = (h - l) / 2
    widths = [ceil(scale * w), ceil(scale * diff)]
    add = sp.Matrix([[0, 0, -r, 0, 0, 0, 0, 0, 1, 0, 0], [-r, r, 0, 0, 0, 0, 1, -1, 0, 0, 0]])
    extra = system.center.col_join(add)
    errors = [m.col_join(sp.zeros(*add.shape)) for m in system.errors]
    for i, size in enumerate(widths):
        mat = sp.zeros(*extra.shape)
        mat[system.center.rows + i, -1] = size
        errors.append(mat)
    return System(system.names, extra, errors), {
        "lag": [str(l), str(h)],
        "slope": str(r),
        "bounds": [str(w), str(diff)],
        "widths": list(map(str, widths)),
    }


def infer(campaign, saved):
    out = {}
    for hidden, key in [(False, "visible"), (True, "hidden")]:
        m = campaign.equations(hidden)
        out[key] = m.solve(old(saved, key))
    if out["hidden"]["status"] == "outer":
        extra, identity = tighten(m, out["hidden"])
        if extra:
            out.update(identity=identity, refined=extra.solve(old(saved, "refined")))
    return out
