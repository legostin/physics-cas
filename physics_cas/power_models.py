"""Variational ports, Rayleigh losses and exact harmonic detector channels."""

from dataclasses import dataclass

import sympy as sp

from .bridge_models import num
from .drive_models import check, integer, matrix
from .enclose_family import Band
from .expressions import Expressions, symbols
from .passive_models import vector
from .response_models import even, k, lagrangian, q, w, z
from .waves_models import labels


def interval(raw):
    lo, hi = vector(raw, 2)
    check(lo <= hi)
    return Band(lo, hi)


def gradient(expr, fields):
    parser = Expressions(fields)
    f = parser.parse(expr)
    v = sp.Matrix([f.diff(x) for x in fields])
    check(
        not parser.nonzero
        and not v.free_symbols
        and any(v)
        and f.expand() == v.dot(fields).expand(),
        "Нужна ненулевая линейная форма по координатам",
    )
    return v


@dataclass
class Model:
    name: str
    params: tuple
    bounds: tuple
    channels: dict
    det: sp.Expr
    guards: tuple
    info: dict

    def regular(self, x):
        return all(g.subs({q: x, k: sp.sqrt(x)}) != 0 for g in self.guards)


def model(name, raw, modes):
    required = {"engine", "model", "port", "loss", "units"}
    check(
        isinstance(raw, dict) and required <= set(raw) <= required | {"sensor", "bounds", "squared"}
    )
    check(raw["engine"] == "lab", "Для power нужен вариационный вход lab")
    spec = raw["model"]
    fields = symbols(spec["variables"])
    n = integer(len(fields), 1, 4)
    limits = raw.get("bounds", {})
    params = symbols(labels(limits))
    squared = symbols(raw.get("squared", []))
    check(len(params) <= 4 and not set(params) & {k, q, w, z} and set(squared) <= set(params))
    check(set(params) <= set(symbols(spec.get("parameters", []))))
    bounds = tuple(interval(limits[str(p)]) for p in params)
    check(all(p not in squared or r.lo >= 0 for p, r in zip(params, bounds, strict=True)))
    A, _, guards = lagrangian(spec, params)
    # Constant kinetic metric. Loss is the Hessian of vᵀΓv/2.
    M = A.diff(w, 2) / 2
    loss = matrix(raw["loss"], n, n)
    check(not M.free_symbols and M.is_positive_definite, "Нужна положительная матрица масс")
    check(loss == loss.T and loss.is_positive_semidefinite, "Потери должны быть неотрицательны")
    A += w * loss
    source = gradient(raw["port"], fields)
    sensor = gradient(raw.get("sensor", raw["port"]), fields)
    D = A.det(method="berkowitz")
    N = ((A + source * sensor.T).det(method="berkowitz") - D).expand()
    # Real coefficients and w=iω. Take products before changing variables.
    DC = D.subs(w, -w)
    NC = N.subs(w, -w)
    forms = {
        "power": N * NC,
        "real": (N * DC + NC * D) / 2,
        "quadrature": sp.cancel((N * DC - NC * D) / (2 * w)),
    }
    den = even(D * DC, params, squared)
    check(sp.degree(den, z) == 2 * n)
    channels = {key: even(forms[key], params, squared) for key in sorted(modes)}
    info = {
        "drive": list(map(str, source)),
        "sensor": list(map(str, sensor)),
        "collocated": source == sensor,
        "variables": list(map(str, params)),
        "squared": list(map(str, squared)),
        "numerator_w": str(sp.factor(N)),
        "determinant_w": str(sp.factor(D)),
        "guards": list(map(str, guards)),
        "denominator": str(sp.factor(den)),
        "numerators": {key: str(sp.factor(f)) for key, f in channels.items()},
    }
    return Model(name, params, bounds, channels, den, guards, info)


@dataclass(frozen=True)
class Detector:
    mode: str
    gain: Band
    offset: Band


@dataclass
class Experiment:
    models: dict
    detectors: dict
    points: dict
    data: dict
    opened: dict
    budget: int
    depth: int
    slices: tuple


def read(spec):
    keys = {"models", "detectors", "points"}
    check(
        isinstance(spec, dict)
        and keys
        <= set(spec)
        <= keys | {"data", "opened", "budget", "depth", "slices", "length_over_pi"}
    )
    detectors = {}
    for name in labels(spec["detectors"]):
        d = spec["detectors"][name]
        check(set(d) == {"mode", "gain", "offset"} and d["mode"] in ("power", "real", "quadrature"))
        detectors[name] = Detector(d["mode"], interval(d["gain"]), interval(d["offset"]))
        check(detectors[name].gain.lo > 0, "Нужна положительная нижняя граница усиления")
    check(1 <= len(detectors) <= 4)
    models = {}
    units = None
    for name in labels(spec["models"]):
        item = spec["models"][name]
        u = item["units"]
        check(
            isinstance(u, list)
            and len(u) == 2
            and all(
                isinstance(row, list)
                and len(row) == 4
                and all(type(a) is int and abs(a) <= 16 for a in row)
                for row in u
            )
        )
        check(units is None or units == u, "Разные размерности входа или выхода")
        units = u
        models[name] = model(name, item, {d.mode for d in detectors.values()})
    check(2 <= len(models) <= 5)
    length = num(spec["length_over_pi"]) if "length_over_pi" in spec else None
    check(length is None or length > 0)
    points = {}
    for name in labels(spec["points"]):
        row = spec["points"][name]
        check(isinstance(row, list) and len(row) == 5 and row[0] in detectors)
        a = num(row[1]) if length is None else (integer(row[1], 1, 10000) / length) ** 2
        b, e = map(num, row[2:4])
        check(a >= 0 and b >= 0 and e >= 0 and (b or detectors[row[0]].mode != "quadrature"))
        points[name] = (row[0], a, b, e, integer(row[4], 1, 10000))
    check(len(points) <= 16)

    def values(key):
        entries = spec.get(key, {})
        check(set(labels(entries)) <= set(points))
        return {s: num(entries[s]) for s in sorted(entries)}

    data, opened = values("data"), values("opened")
    check(not set(data) & set(opened))
    slices = spec.get("slices", [])
    check(isinstance(slices, list) and len(slices) <= 4)
    slices = tuple(map(num, slices))
    check(len(set(slices)) == len(slices) and all(x >= 0 for x in slices))
    return Experiment(
        models,
        detectors,
        points,
        data,
        opened,
        integer(spec.get("budget", 0), 0, 10000),
        integer(spec.get("depth", 6), 0, 12),
        slices,
    )
