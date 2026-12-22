"""Lift pairs of fractional responses and certify clashes over parameter boxes."""

from dataclasses import dataclass, replace
from fractions import Fraction as Q
from itertools import product

import sympy as sp

from .drive_fit import old
from .drive_models import check
from .feedback_graphs import fit, projection
from .feedback_models import unit
from .repair_models import Band
from .resolve_bounds import interval
from .resolve_models import Effect, Form, affine
from .response_models import Pole, k, q, z


@dataclass
class Signal:
    top: sp.Expr
    bottom: sp.Expr
    error: Q
    envelope: Q

    @property
    def width(self):
        return self.error + self.envelope

    def at(self, params, point):
        vals = dict(zip(params, point, strict=True))
        return Q(self.top.subs(vals) / self.bottom.subs(vals))

    def show(self):
        return {
            "top": str(self.top),
            "bottom": str(self.bottom),
            "error": str(self.error),
            "envelope": str(self.envelope),
        }


def extremes(form, bounds):
    lo = hi = form.offset
    for v, (a, b) in zip(form.row, bounds, strict=True):
        lo += v * (a if v > 0 else b)
        hi += v * (b if v > 0 else a)
    return lo, hi


def signal(m, point):
    a, b, e, _ = point
    if not m.mass.subs(q, a) or any(t.subs({q: a, k: sp.sqrt(a)}) == 0 for t in m.guards):
        raise Pole
    N, D = (v.subs({q: a, z: b}) for v in (m.top, m.bottom))
    low, high = extremes(affine(D, m.params), m.bounds)
    if low <= 0 <= high:
        raise Pole
    if high < 0:
        N, D = -N, -D
    band = m.enclosure(a, b)
    extra = Q(0)
    if band:
        center = Q(N / D)
        check(band.contains(center))
        extra = max(center - band.lo, band.hi - center)
    return Signal(N, D, e + m.slack, extra)


class Region:
    """Closed affine constraints, with optional outer bounds on bilinear products."""

    def __init__(self, left, right=None):
        self.left = left
        self.right = right
        self.bounds = list(left.bounds)
        self.a = sp.symbols(f"a0:{len(self.bounds)}")
        self.b = ()
        if right:
            self.b = sp.symbols(f"b0:{len(right.bounds)}")
            self.bounds.extend(right.bounds)
        self.maps = [dict(zip(left.params, self.a, strict=True))]
        if right:
            self.maps.append(dict(zip(right.params, self.b, strict=True)))
        pairs = list(product(self.a, self.b))
        aux = sp.symbols(f"p0:{len(pairs)}")
        self.vars = self.a + self.b + aux
        self.lift = {x * y: u for (x, y), u in zip(pairs, aux, strict=True)}
        facets = []
        for (x, y), u in zip(pairs, aux, strict=True):
            l, h = self.bounds[self.vars.index(x)]
            s, t = self.bounds[self.vars.index(y)]
            values = [a * b for a in (l, h) for b in (s, t)]
            self.bounds.append((min(values), max(values)))
            # McCormick facets. Every true product lies in the lifted box.
            facets.extend(
                (
                    l * y + s * x - l * s - u,
                    h * y + t * x - h * t - u,
                    u - h * y - s * x + h * s,
                    u - l * y - t * x + l * t,
                )
            )
        self.ids = tuple(range(len(self.vars)))
        self.rows = [
            Band(str(v), unit(len(self.vars), i), Q(0), (l + h) / 2, (h - l) / 2)
            for i, (v, (l, h)) in enumerate(zip(self.vars, self.bounds, strict=True))
        ]
        for i, f in enumerate(facets):
            self.le(f"product{i}", f)

    def rename(self, f, i):
        return f.xreplace(self.maps[i])

    def form(self, expr):
        if not self.vars:
            return Form((), Q(expr))
        f = sp.expand(expr)
        for xy, u in self.lift.items():
            f = f.subs(xy, u)
        return affine(f, self.vars)

    def le(self, name, expr):
        """Upper half-space f≤0, with the opposite face implied by the box."""
        f = self.form(expr)
        lo, hi = extremes(f, self.bounds)
        if hi <= 0:
            return
        lower = min(lo, Q(0))
        self.rows.append(Band(name, f.row, Q(0), lower / 2 - f.offset, -lower / 2))

    def eq(self, name, expr):
        f = self.form(expr)
        if f.offset or any(f.row):
            self.rows.append(Band(name, f.row, Q(0), -f.offset, Q(0)))

    def constrain(self, samples, values, i=0):
        for key, y in sorted(values.items()):
            r = samples[key]
            N, D = self.rename(r.top, i), self.rename(r.bottom, i)
            self.le(f"obs{i}_{key}_hi", N - (y + r.width) * D)
            self.le(f"obs{i}_{key}_lo", (y - r.width) * D - N)

    def common(self, key, left, right):
        x, y = self.rename(left.top, 0), self.rename(left.bottom, 0)
        u, v = self.rename(right.top, 1), self.rename(right.bottom, 1)
        r = x * v - u * y
        pad = (left.width + right.width) * y * v
        self.le(key + "_hi", r - pad)
        self.le(key + "_lo", -r - pad)

    def original(self, raw):
        m = len(self.a)
        return tuple(map(Q, raw[:m])), tuple(map(Q, raw[m : m + len(self.b)]))

    def solve(self, saved, project=False):
        result = fit(self.rows, self.ids, saved)
        record = {"fit": result, "rows": len(self.rows)}
        if "conflict" in result:
            record["exclusion"] = {self.rows[int(j)].name: w for j, w in result["conflict"].items()}
        elif project:
            record["projections"] = [
                projection(
                    self.rows, self.ids, unit(len(self.ids), j), old(saved, "projections", j)
                )
                for j in range(len(self.a) + len(self.b))
            ]
        return record


def matches(m, samples, data, params):
    return all(
        abs(samples[key].at(m.params, params) - value) <= samples[key].error
        for key, value in data.items()
    )


def train(m, samples, data, saved):
    region = Region(m)
    region.constrain(samples, data)
    rec = region.solve(saved, True)
    if "conflict" in rec["fit"]:
        return rec | {"status": "excluded"}
    point = tuple(map(Q, rec["fit"]["point"]))
    rec["status"] = "witness" if matches(m, samples, data, point) else "outer"
    rec["ranges"] = {str(p): v["range"] for p, v in zip(m.params, rec["projections"], strict=True)}
    return rec


def predict(m, samples, data, training, saved):
    if training["status"] == "excluded":
        return {}
    region = Region(m)
    region.constrain(samples, data)
    forecasts = {}
    for key, s in samples.items():
        if s is None or key in data:
            continue
        if m.params:
            goal = Effect(affine(s.top, m.params), affine(s.bottom, m.params))
            box = interval(region.rows, goal, training["fit"]["point"], old(saved, key, "response"))
        else:
            box = {"range": [str(Q(s.top / s.bottom))] * 2}
        a, b = map(Q, box["range"])
        forecasts[key] = {"response": box, "readings": [str(a - s.width), str(b + s.width)]}
    return forecasts


def overlap(left, right, samples, data, keys, saved):
    region = Region(left, right)
    A, B = samples[left.name], samples[right.name]
    region.constrain(A, data, 0)
    region.constrain(B, data, 1)
    for name in keys:
        region.common(name, A[name], B[name])
    rec = region.solve(saved)
    if "conflict" in rec["fit"]:
        return rec | {"status": "separated"}
    # An outer box can mask an exact common record. Retry with the actual
    # representatives before reporting the overlap as unresolved.
    if any(v and v.envelope for row in (A, B) for v in row.values()):
        rows = [{k: replace(v, envelope=Q(0)) for k, v in row.items() if v} for row in (A, B)]
        nominal = Region(left, right)
        for i, row in enumerate(rows):
            nominal.constrain(row, data, i)
        for name in keys:
            nominal.common(name, rows[0][name], rows[1][name])
        rec["nominal"] = nominal.solve(old(saved, "nominal"))
        if "conflict" in rec["nominal"]["fit"]:
            return rec | {"status": "unresolved"}
    a, b = region.original(rec.get("nominal", rec)["fit"]["point"])
    if matches(left, A, data, a) and matches(right, B, data, b):
        readings = {}
        for key in keys:
            x, y = A[key].at(left.params, a), B[key].at(right.params, b)
            lo = max(x - A[key].error, y - B[key].error)
            hi = min(x + A[key].error, y + B[key].error)
            if lo > hi:
                break
            readings[key] = str((lo + hi) / 2)
        else:
            return rec | {
                "status": "overlap",
                "common": readings,
                "point": [list(map(str, a)), list(map(str, b))],
            }
    return rec | {"status": "unresolved"}
