"""Learn edge responses as differences of one function of endpoint features."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import prod

import sympy as sp

from .bridge_models import num
from .campaign_closure import sections
from .expressions import symbols
from .implicit_models import monomials
from .latent_fit import strings
from .latent_models import axis, band, read, vector


def check(ok, message="Проверьте постановку задачи revise"):
    if not ok:
        raise ValueError(message)


def matrix(columns, m):
    return sp.Matrix(columns).T if columns else sp.zeros(m, 0)


def basis(columns, m):
    pivots = matrix(columns, m).rref()[1]
    return tuple(columns[i] for i in pivots)


def edge(pair, states):
    check(isinstance(pair, list) and len(pair) == 2 and all(k in states for k in pair))
    return tuple(states[k] for k in pair)


def difference(pair, f):
    a, b = pair
    return f(b) - f(a)


def label(features, powers):
    return "*".join(k if a == 1 else f"{k}^{a}" for k, a in zip(features, powers, strict=True) if a)


@dataclass(frozen=True)
class Term:
    name: str
    powers: tuple
    values: tuple
    extra: Q | None

    def report(self):
        item = {"term": self.name, "powers": list(self.powers), "column": strings(self.values)}
        if self.extra is not None:
            item["future"] = str(self.extra)
        return item


@dataclass(frozen=True)
class Design:
    source: object
    sections: dict
    edges: tuple
    dictionary: tuple
    degree: int
    potential: tuple
    unrestricted: tuple
    profile: tuple | None
    future: object
    responses: dict
    reading: tuple | None
    frontier: tuple | None


def parse(spec):
    required = {"features", "states", "edges", "degree", "table"}
    check(
        isinstance(spec, dict)
        and required
        <= spec.keys()
        <= required | {"checks", "profile", "forecast", "reading", "frontier"}
    )
    raw = spec["table"]
    check(
        isinstance(raw, dict)
        and {"rows", "axes", "effects"} <= raw.keys() <= {"rows", "axes", "frames", "effects"}
    )
    q = read(raw)
    check(1 <= len(q.effects) <= 4 and len(q.rows) <= 16 and q.missing is None)
    check(
        all(any(a for a, _ in col) and not any(e for _, e in col) for col in q.effects.values()),
        "Укажите точные ненулевые исходные формы отклика",
    )
    check(isinstance(spec["edges"], dict) and spec["edges"].keys() == raw["rows"].keys())
    checks = sections(q, {}, spec.get("checks", {}))
    features = spec["features"]
    symbols(features)
    n = len(features)
    degree = spec["degree"]
    check(1 <= n <= 6 and type(degree) is int and 1 <= degree <= 5)
    check(isinstance(spec["states"], dict) and 1 <= len(spec["states"]) <= 50)
    symbols(list(spec["states"]))
    states = {k: vector(row, n) for k, row in spec["states"].items()}
    pairs = tuple(edge(spec["edges"][r.name], states) for r in q.rows)
    future = held = measurement = None
    responses = {}
    if "forecast" in spec:
        test = spec["forecast"]
        check(isinstance(test, dict) and set(test) == {"name", "edge", "row", "responses"})
        name = test["name"]
        check(
            name not in raw["rows"]
            and isinstance(test["responses"], dict)
            and test["responses"]
            and test["responses"].keys() <= q.effects.keys()
        )
        responses = {k: num(v) for k, v in test["responses"].items()}
        future = read(
            {"axes": raw["axes"], "frames": raw.get("frames", {}), "rows": {name: test["row"]}}
        )
        check(future.missing is not None, "Для прогноза оставьте один пропуск")
        held = edge(test["edge"], states)
    if "reading" in spec:
        check(future is not None)
        measurement = band(spec["reading"])
    profile = None
    if "profile" in spec:
        profile = vector(spec["profile"], q.n)
        check(any(profile))

    # Constants and monomials that vanish on training edges can still witness
    # an ambiguity on a new edge. Only discard columns that vanish on both.
    library = []
    for powers in sorted(monomials(n, degree), key=lambda a: (sum(a), tuple(-x for x in a))):

        def value(point, powers=powers):
            return prod(x**a for x, a in zip(point, powers, strict=True))

        col = tuple(difference(pair, value) for pair in pairs)
        extra = difference(held, value) if held else None
        if any(col) or extra:
            library.append(Term(label(features, powers), powers, col, extra))
    check(len(library) <= 120, "Слишком много мономов для поиска revise")
    points = sorted({x for pair in pairs for x in pair})
    potential = basis(
        [tuple(Q((y == pt) - (x == pt)) for x, y in pairs) for pt in points], len(q.rows)
    )
    independent = tuple(axis(len(pairs), j) for j in range(len(pairs)))
    frontier = None
    if "frontier" in spec:
        cfg = spec["frontier"]
        check(
            isinstance(cfg, dict) and set(cfg) == {"terms", "ceiling"} and type(cfg["terms"]) is int
        )
        limit = num(cfg["ceiling"])
        check(0 <= cfg["terms"] <= 16 and 0 <= limit < 1)
        frontier = (cfg["terms"], limit)
    return Design(
        q,
        checks,
        pairs,
        tuple(library),
        degree,
        potential,
        independent,
        profile,
        future,
        responses,
        measurement,
        frontier,
    )


def from_campaign(report, options):
    """Retain training closures and the actual errors of the opened probes."""
    from . import campaign

    check(
        report.get("format") == campaign.FORMAT and report["status"] == "rejected",
        "Ожидается результат campaign с исключёнными моделями",
    )
    spec = report["input"]
    table = spec["latent"]
    check(
        isinstance(options, dict)
        and not options.keys() & {"table", "checks", "forecast", "reading"}
    )
    check(
        table.get("terms") == 1
        and not table.get("always")
        and table.keys() <= {"axes", "frames", "rows", "effects", "terms"}
    )
    values = {}
    for key, reading in spec.get("observed", {}).items():
        item = spec["probes"][key]
        check(len(item["weights"]) == 1 and not item.get("drift"))
        name, w = next(iter(item["weights"].items()))
        check(num(w) == 1 and name not in values)
        values[name] = [reading, item["error"]]
    rows = {}
    for name, (frame, x) in table["rows"].items():
        if "?" in x:
            check(name in values, "Нужны прямые показания для всех пропусков")
            x = [values.pop(name) if v == "?" else v for v in x]
        rows[name] = [frame, x]
    check(not values)
    return dict(
        options,
        table={k: v for k, v in table.items() if k != "terms"} | {"rows": rows},
        checks=spec.get("checks", {}),
    )
