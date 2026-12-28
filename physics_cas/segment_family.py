"""A uniform trajectory bound for affine initial data, including the endpoints."""

from copy import deepcopy
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from functools import lru_cache

from . import evolve
from .evolve_bounds import amplitude, certify, reference, up
from .evolve_model import compile_model
from .levels_models import number
from .mixing_cover import check
from .mixing_wave import Wave, quadratures


def shift(initial, delta, x):
    check(isinstance(delta, dict) and delta.keys() <= {"p", "q", "offset", "drift"})
    row = dict(initial)
    for k in ("p", "q"):
        start = quadratures(initial[k])
        step = quadratures(delta.get(k, [0, 0]))
        row[k] = [str(a + x * b) for a, b in zip(start, step, strict=True)]
    for k in ("offset", "drift"):
        row[k] = str(number(initial.get(k, 0)) + x * number(delta.get(k, 0)))
    return row


def difference(a, b):
    def change(p, q):
        return tuple(y - x for x, y in zip(p, q, strict=True))

    return replace(a, p=change(a.p, b.p), q=change(a.q, b.q), offset=Q(0), drift=Q(0))


def majorant(a, b):
    # For each quadrature, convex interpolation cannot exceed the larger
    # endpoint modulus. All tube and energy upper estimates are monotone in
    # these moduli, including the absolute-moment estimate for signed waves.
    initial = {"reference": str(a.reference)}
    for k in ("p", "q"):
        initial[k] = [
            str(max(abs(x), abs(y))) for x, y in zip(getattr(a, k), getattr(b, k), strict=True)
        ]
    return initial


def bend(d, T):
    x = amplitude(d.p, d.slow, T)
    y = amplitude(d.q, d.fast, T)
    return up((abs(d.m) * (x * x + y * y) / 2 + abs(d.n) * x * y) / 4)


@dataclass(frozen=True)
class Family:
    waves: tuple
    horizon: Q
    radius: Q
    tube: tuple
    distance: Q
    signal_error: Q
    chord_error: Q

    @property
    def ref(self):
        return self.waves[0].reference

    @property
    def all_error(self):
        return self.signal_error + self.chord_error


def family(z):
    run = z["guard"]
    check(run["status"] == "bounded")
    a, b = map(Wave.load, z["endpoints"])
    return Family(
        (a, b, difference(a, b)),
        Q(z["horizon"]),
        Q(z["potential"]["radius_sq"]),
        tuple(map(Q, run["tube"])),
        Q(run["distance"]),
        Q(run["total_error"]),
        Q(z["chord_error"]),
    )


@lru_cache(maxsize=512)
def one_channel(w, rows, response, gate, level, horizon, tol, error):
    data = {
        "rows": {key: list(row) for key, row in rows},
        "response": response,
        "gate": gate,
        "level": level,
    }
    return evolve.channel(w, data, horizon, tol, error)


def test_channels(z, table, tol):
    # Each endpoint level can be interpolated, one common level per channel.
    # The extra allowance covers the departure from the chord on the entire line.
    from .relay import named

    f = family(z)
    out = {}
    for k in named(table, 8):
        d = table[k]
        check(isinstance(d, dict) and d.keys() == {"rows", "response", "gate", "level"})
        rows = d["rows"]
        named(rows, 256)
        check(all(isinstance(v, list) for v in rows.values()))
        data = tuple((s, tuple(rows[s])) for s in sorted(rows))
        values = [
            one_channel(w, data, d["response"], d["gate"], d["level"], f.horizon, tol, f.all_error)
            for w in f.waves[:2]
        ]
        out[k] = {
            "ends": deepcopy(values),
            "passed": all(r["status"] == "possible" for r in values),
        }
    return out


def prepare(spec):
    check(
        isinstance(spec, dict)
        and {"source", "line", "range"}
        <= spec.keys()
        <= {"source", "line", "range", "horizon", "padding"}
    )
    src = spec["source"]
    check(
        isinstance(src, dict)
        and {"potential", "initial", "horizon", "padding"}
        <= src.keys()
        <= {"potential", "initial", "horizon", "padding", "channels", "tolerance"}
    )
    model = compile_model(src["potential"])
    T = number(spec.get("horizon", src["horizon"]))
    pad = number(spec.get("padding", src["padding"]))
    tol = number(src.get("tolerance", "1/1000"))
    check(0 < number(src["horizon"]) <= T and number(src["padding"]) > 0 and 0 < tol <= 1)
    lo, hi = quadratures(spec["range"])
    check(lo <= hi)
    endpoints = [reference(model, shift(src["initial"], spec["line"], x)) for x in (lo, hi)]
    a, b = [e[1] for e in endpoints]
    z = certify(model, majorant(a, b), T, pad)
    result = {
        "potential": model.record(),
        "guard": z,
        "endpoints": [e[0] for e in endpoints],
        "horizon": str(T),
        "chord_error": str(bend(difference(a, b), T)),
    }
    valid = z["status"] == "bounded" and z["energy"]["status"] == "inside"
    if "channels" in src and z["status"] == "bounded":
        result["channels"] = test_channels(result, src["channels"], tol)
        valid = valid and all(d["passed"] for d in result["channels"].values())
    # Failure of a sufficient upper bound does not exclude any member.
    result["status"] = "covered" if valid else "unresolved"
    return result
