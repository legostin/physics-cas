"""Compile shared uncertain coefficient modes from the measurement table of coherence."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations

from . import coherence_models
from .coherence_models import number
from .expressions import symbols


def check(ok, msg="Проверьте постановку задачи calibrate"):
    if not ok:
        raise ValueError(msg)


def ratio(v):
    return Q(number(v))


@dataclass(frozen=True)
class Model:
    table: coherence_models.Problem
    n: int
    size: int
    observed: tuple
    rows: dict
    drivers: dict
    plans: tuple
    fixed: list


def compile_modes(modes, channels, rows):
    check(isinstance(modes, dict) and len(modes) <= 12)
    symbols(list(modes))
    drivers = {}
    for name, mode in sorted(modes.items()):
        check(isinstance(mode, dict) and set(mode) == {"driver", "effect"})
        d, h = mode["driver"], mode["effect"]
        check(
            isinstance(d, dict)
            and d.keys() <= set(channels)
            and isinstance(h, dict)
            and h.keys() <= rows.keys()
        )
        v = tuple(ratio(d.get(k, "0")) for k in channels)
        check(any(v) and any(ratio(a) for a in h.values()))
        drivers[name] = v
        rows = {k: row + (ratio(h.get(k, "0")),) for k, row in rows.items()}
    return drivers, rows


def parse(spec):
    check(isinstance(spec, dict) and {"table"} <= spec.keys() <= {"table", "modes", "bounds"})
    raw = spec["table"]
    q = coherence_models.parse(raw)
    sources = {r.source for r in (q.targets | q.probes).values()}
    check(len(sources) == 1, "Цели и пробы должны относиться к одному источнику")
    (source,) = sources
    observed = tuple(k for k, r in q.observations.items() if r.source == source)
    check(
        all(k in observed or r.band.lo <= 0 <= r.band.hi for k, r in q.observations.items()),
        "У других источников нужен допустимый нулевой отклик",
    )
    rows = {
        k: tuple(map(Q, r.band.row))
        for k, r in (q.observations | q.probes | q.targets).items()
        if r.source == source
    }
    drivers, rows = compile_modes(spec.get("modes", {}), q.channels, rows)
    n = len(q.channels)
    size = n + len(drivers)
    fixed = []
    if "bounds" in spec:
        bounds = spec["bounds"]
        check(isinstance(bounds, dict) and bounds.keys() <= set(q.channels))
        for k, raw_band in sorted(bounds.items()):
            lo, hi = map(Q, coherence_models.bounds(raw_band))
            v = tuple(Q(int(i == q.channels.index(k))) for i in range(size))
            fixed.extend(((v, hi), (tuple(-x for x in v), -lo)))
    plans = tuple(
        combo
        for m in range(len(q.probes) + 1)
        for combo in combinations(q.probes, m)
        if sum(q.costs[k] for k in combo) <= q.budget
    )
    check(len(plans) <= 512, "Слишком много планов для calibrate")
    return Model(q, n, size, observed, rows, drivers, plans, fixed)


def from_coherence(parent, cfg):
    from .coherence import FORMAT

    check(parent["format"] == FORMAT and parent["status"] == "forecast")
    check(isinstance(cfg, dict) and cfg.keys() <= {"bounds", "modes"})
    return {"table": parent["input"], **cfg}
