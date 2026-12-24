"""Independent bounded measurements, with optional arbitrary failures by source."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import comb

import sympy as sp

from . import repair_models
from .bridge_models import num
from .expressions import Expressions, symbols
from .repair_models import Band

TRUST = "-"


def check(ok, message="Проверьте данные resilient"):
    if not ok:
        raise ValueError(message)


def natural(k, lo, hi):
    check(type(k) is int and lo <= k <= hi)
    return k


def vector(raw, n):
    check(isinstance(raw, list) and len(raw) == n)
    return tuple(map(num, raw))


@dataclass(frozen=True)
class Sample:
    group: str
    band: Band
    cost: int = 0


@dataclass(frozen=True)
class Problem:
    names: tuple
    basis: tuple
    terms: int
    always: tuple
    faults: int
    target: tuple
    tolerance: Q | None
    data: tuple
    menu: tuple
    pulses: dict

    def supports(self):
        extra = [j for j in range(len(self.names)) if j not in self.always]
        for size in range(self.terms + 1):
            for choice in combinations(extra, size):
                yield tuple(sorted(self.always + choice))


def direct(spec):
    names = spec["names"]
    symbols(names)
    n = len(names)
    raw = spec.get("rows", {})
    check(isinstance(raw, dict))
    symbols(list(raw))
    rows = []
    for name, entry in sorted(raw.items()):
        check(isinstance(entry, list) and len(entry) == 4)
        group, coeff, y, e = entry
        rows.append(Sample(group, Band(name, vector(coeff, n), Q(0), num(y), num(e))))
    return names, names, rows, [], {}


def from_enclose(spec):
    """Require one independent measured scalar per affine equation."""
    source = spec["enclose"]
    check(
        isinstance(source, dict)
        and {"unknowns", "equations", "readings"}
        <= set(source)
        <= {"unknowns", "equations", "readings", "terms"}
    )
    names = source["unknowns"]
    keys = sorted(source["readings"])
    equations = source["equations"]
    check(isinstance(equations, list) and len(equations) == len(keys))
    xs = symbols(names + keys)
    lang = Expressions(xs)
    rows = []
    used = set()
    for raw in equations:
        expr = lang.parse(raw)
        check(not lang.nonzero)
        poly = sp.Poly(expr, *xs, domain=sp.QQ)
        check(poly.total_degree() <= 1, "Нужны точные коэффициенты при параметрах")
        coeff = [Q(poly.coeff_monomial(x)) for x in xs]
        terms = [(key, v) for key, v in zip(keys, coeff[len(names) :], strict=True) if v]
        check(
            len(terms) == 1 and terms[0][0] not in used,
            "Для каждой строки нужно отдельное измерение",
        )
        key, v = terms[0]
        used.add(key)
        lo, hi = vector(source["readings"][key], 2)
        check(lo <= hi)
        row = tuple(-x / v for x in coeff[: len(names)])
        rows.append(Sample(key, Band(key, row, -Q(poly.TC()) / v, (lo + hi) / 2, (hi - lo) / 2)))
    return names, names, rows, [], {}


def from_repair(spec):
    source = spec["repair"]
    p = repair_models.read(source)
    check(
        not any(g["offset"] for g in source["series"]),
        "Задайте общий сдвиг отдельным коэффициентом в names и always",
    )
    check(all(r.y is None for r in p.test), "Открывайте контроль после планирования")
    names = [f"t{i}" for i in range(len(p.terms))]

    def rows(items, cost):
        return [Sample(r.name.split(".")[0], r, cost) for r in items]

    return names, [t.show(p.names) for t in p.terms], rows(p.train, 0), rows(p.test, 1), {}


def from_collision(spec):
    from . import collision, hidden
    from .collision_series import factor, fields, read

    raw = spec["collision"]
    parent = collision.study(raw)
    check(
        parent["status"] == "open" and not raw.get("readings"),
        "Начните с плана до открытия задержек",
    )
    _, space, prior, _ = hidden.run(raw["hidden"])
    names = [f"t{i}" for i in range(len(space.modes))]
    rows = [
        Sample(TRUST, Band(f"fixed{i}", tuple(map(Q, r.row)), Q(0), Q(r.rhs), Q(0)))
        for i, r in enumerate(prior)
    ]
    scans = spec["scans"]
    check(isinstance(scans, dict) and 1 <= len(scans) <= 40)
    symbols(list(scans))
    menu = []
    pulses = {}
    for key, item in sorted(scans.items()):
        check(isinstance(item, list) and len(item) == 5)
        group, idx, scale, error, cost = item
        plan = parent["plan"][natural(idx, 0, len(parent["plan"]) - 1)]
        pulse = plan["pulse"].copy()
        for field in ("electric", "magnetic"):
            pulse[field] = [str(Q(t) * num(scale)) for t in pulse[field]]
        k, d, h, a, b = read(pulse, space.m)
        check(k == 2 or (not any(d) and not any(h)), "Нужен линейный по коэффициентам сигнал")
        c = factor(k, a)
        row = tuple(Q(c * w) for w in space.row(fields(d, h, a, b), k + 2))
        menu.append(Sample(group, Band(key, row, Q(0), None, num(error)), cost))
        pulses[key] = pulse
    return names, parent["basis"], rows, menu, pulses


def from_amplitude(spec):
    from . import amplitude

    return amplitude.samples(spec["amplitude"], spec["scans"])


def read(spec):
    from .intensity_pairs import reading, samples

    check(isinstance(spec, dict))
    modes = {
        "names": (direct, {"rows"}),
        "enclose": (from_enclose, set()),
        "repair": (from_repair, set()),
        "collision": (from_collision, {"scans"}),
        "amplitude": (from_amplitude, {"scans"}),
        "intensity": (samples, {"scans"}),
    }
    found = modes.keys() & spec.keys()
    check(len(found) == 1)
    mode = next(iter(found))
    build, extra = modes[mode]
    check(
        {mode, "target", "faults", "terms"}
        <= set(spec)
        <= {
            mode,
            "terms",
            "always",
            "faults",
            "target",
            "tolerance",
            "options",
            "opened",
            "groups",
            "costs",
            "precision",
        }
        | extra
    )
    names, basis, rows, menu, pulses = build(spec)
    n = len(names)
    check(1 <= n <= 32)
    always = spec.get("always", [])
    symbols(always)
    check(set(always) <= set(names))
    ids = tuple(names.index(k) for k in always)
    terms = natural(spec["terms"], 0, n - len(ids))
    check(sum(comb(n - len(ids), k) for k in range(terms + 1)) <= 2048, "Слишком много подмножеств")
    faults = natural(spec["faults"], 0, 5)
    target = vector(spec["target"], n)
    tolerance = num(spec["tolerance"]) if "tolerance" in spec else None
    check(any(target) and (tolerance is None or tolerance >= 0))
    check(
        type(spec.get("precision", False)) is bool
        and not (spec.get("precision") and tolerance is not None)
    )
    opts = spec.get("options", {})
    check(isinstance(opts, dict) and not (mode in ("collision", "amplitude", "intensity") and opts))
    symbols(list(opts))
    for key, entry in sorted(opts.items()):
        check(isinstance(entry, list) and len(entry) == 4)
        group, row, e, cost = entry
        menu.append(Sample(group, Band(key, vector(row, n), Q(0), None, num(e)), cost))
    groups, costs, opened = (spec.get(k, {}) for k in ("groups", "costs", "opened"))
    allkeys = [r.band.name for r in rows + menu]
    choices = {r.band.name for r in menu}
    check(len(set(allkeys)) == len(allkeys) and len(allkeys) <= 192 and len(menu) <= 40)
    check(
        isinstance(groups, dict)
        and groups.keys() <= set(allkeys)
        and isinstance(costs, dict)
        and costs.keys() <= choices
        and isinstance(opened, dict)
        and opened.keys() <= choices
    )
    data, options = [], []
    for item in rows + menu:
        r = item.band
        check(r.width >= 0)
        g = groups.get(r.name, item.group)
        if g != TRUST:
            symbols([g])
        if r.name in opened:
            value = reading(opened[r.name]) if mode == "intensity" else num(opened[r.name])
            r = Band(r.name, r.row, r.fixed, value, r.width)
        if r.y is None:
            options.append(Sample(g, r, natural(costs.get(r.name, item.cost), 1, 10**6)))
        else:
            data.append(Sample(g, r))
    return Problem(
        tuple(names),
        tuple(basis),
        terms,
        ids,
        faults,
        target,
        tolerance,
        tuple(data),
        tuple(options),
        pulses,
    )
