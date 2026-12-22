"""Generate and exclude mixtures of charge-even and charge-odd forces."""

from dataclasses import dataclass, replace
from itertools import combinations, product

import sympy as sp

from . import quadratic
from .bands import ONE, ZERO
from .exchange import FORMAT, Run, _bounds, _table, _weights
from .expressions import Expressions, symbols
from .matter import read_charges
from .quadratic_lean import QuadraticProof
from .synthesis import sparse, vector


@dataclass(frozen=True)
class Reading:
    name: str
    cost: int
    # Numerator and denominator after subtracting the baseline.
    base: sp.Rational
    numerator: dict
    denominator: dict
    lo: sp.Rational
    hi: sp.Rational
    sources: dict
    factor: sp.Rational

    def forms(self, sector):
        a, b = self.numerator[sector], self.denominator[sector]
        return ((self.lo - self.base) * b - a, a - (self.hi - self.base) * b)

    def predict(self, modes):
        a = sum((m.signal(self.numerator[m.sector]) for m in modes), ZERO)
        b = sum((m.signal(self.denominator[m.sector]) for m in modes), ONE)
        if b < 0 or b == 0 and a:
            raise ArithmeticError("Неверная нормировка прогноза")
        if b == 0:
            return None
        val = self.base + a / b
        if not self.lo <= val <= self.hi:
            raise ArithmeticError("Прогноз нарушает заданную полосу")
        return str(val)


def _parse(name, item, charges, parity, sectors, probe=False, aliases=None):
    symbols([name])
    if not isinstance(item, dict):
        raise TypeError("Нужна таблица измерения")
    kinds = set(item) - {"band", "source", "scale"} - ({"cost"} if probe else set())
    if len(kinds) != 1 or not kinds <= {"eta", "ratio", "difference"}:
        raise ValueError("Укажите ровно одну пару eta, ratio или difference")
    kind = kinds.pop()
    pair = item[kind]
    if len(symbols(pair)) != 2 or set(pair) - set(charges):
        raise ValueError("Проверьте названия двух пробных тел")
    weights = _weights(item.get("source"), charges)
    factor = Expressions(()).parse(item.get("scale", "1"))
    cost = item.get("cost", 1)
    if factor <= 0 or type(cost) is not int or not 1 <= cost <= 10**6:
        raise ValueError("Нужны положительный масштаб и целая стоимость")
    lo, hi = _bounds(item.get("band"))
    base = factor if kind == "ratio" else ZERO
    if kind != "difference" and (lo == hi or sum(weights.values()) != 1):
        raise ValueError("Для отношения задайте ненулевую ширину и сумму весов источников 1")
    num, den, sources = {}, {}, {}
    n = len(next(iter(charges.values())))
    for sector in sectors:

        def q(s, sector=sector):
            return sp.Matrix(charges[s]) * (parity[s] if sector == "vector" else ONE)

        src = sum((w * q((aliases or {}).get(s, s)) for s, w in weights.items()), sp.zeros(n, 1))
        sources[sector] = src
        sign = -ONE if sector == "vector" else ONE
        a, b = (sign * (src * q(s).T + q(s) * src.T) / 2 for s in pair)
        num[sector] = factor * (a - b)
        den[sector] = {"eta": (a + b) / 2, "ratio": b, "difference": sp.zeros(n)}[kind]
    return Reading(name, cost, base, num, den, lo, hi, sources, factor)


def _block(allowed):
    return {sector: [j for s, j in allowed if s == sector] for sector, _ in allowed}


def _compile(readings, allowed, window):
    blocks = _block(allowed)
    forms = {s: [] for s in blocks}
    preferred = {s: [] for s in blocks}
    bounds = []
    for r in readings:
        limits = r.base - r.lo, r.hi - r.base
        if window is None and min(limits) <= 0:
            raise ValueError(
                "Для данных, исключающих фон или касающихся его границы, задайте strength"
            )
        scales = [abs(b) or ONE for b in limits]
        bounds.extend(v / u for v, u in zip(limits, scales, strict=True))
        for s, idx in blocks.items():
            for a, u in zip(r.forms(s), scales, strict=True):
                forms[s].append(a.extract(idx, idx) / u)
            # A direction orthogonal to a source turns its signal off.
            # Keep these as proposals, tested against the current dual.
            preferred[s].extend(r.sources[s].extract(idx, [0]).T.nullspace())
    return forms, tuple(bounds), preferred


def _matrix(a):
    return [vector(row) for row in a.tolist()]


def _compact(result, forms, readings):
    units = [d / r.factor for r in readings for d in (r.base - r.lo, r.hi - r.base)]
    return quadratic.compact(result, forms, units)


def _certificate(result, blocks, channels):
    out = {}
    for sector, terms in result.certificates.items():
        out[sector] = [{"weight": str(w), "axis": vector(v)} for w, v in terms]
    return {
        "prices": sparse(result.prices),
        "integer_weights": sparse(result.integer_weights),
        "floor": str(result.floor),
        "squares": out,
        "channels": {s: [channels[j] for j in idx] for s, idx in blocks.items()},
    }


class Search:
    def __init__(self, channels, sectors, observations, probes, config, vertices):
        self.channels = channels
        self.all = tuple((s, j) for s in sectors for j in range(len(channels)))
        self.obs = observations
        self.probes = probes
        self.vertices = vertices
        self.target = Expressions(()).parse(config["target"]) if "target" in config else None
        self.window = _bounds(config["strength"]) if "strength" in config else None
        if self.target is not None and (self.target <= 0 or self.window is not None):
            raise ValueError("Для target требуется положительный предел без strength")
        if vertices and self.target is None:
            raise ValueError("Для source_ranges задайте target")
        self.steps = config.get("steps", 24)
        if type(self.steps) is not int or not 0 <= self.steps <= 96:
            raise ValueError("Нужен целый бюджет от 0 до 96")
        self.tolerance = Expressions(()).parse(config.get("tolerance", "1/1000"))
        self.proof = QuadraticProof()

    def _fixed(self, allowed, readings, counterexample=False):
        blocks = _block(allowed)
        forms, bounds, preferred = _compile(readings, allowed, self.window)
        result = quadratic.solve(
            forms,
            bounds,
            window=self.window,
            preferred=preferred,
            steps=self.steps,
            tolerance=self.tolerance,
            target=self.target,
        )
        if counterexample and result.status not in ("UNBOUNDED", "ABOVE_TARGET"):
            return None
        if self.target is not None and result.status == "BOUNDED":
            result = _compact(result, forms, readings)
        report = {
            "status": result.status,
            "trace": result.trace,
            "support": {s: [self.channels[j] for j in idx] for s, idx in blocks.items()},
            "readings": [r.name for r in readings],
        }
        if result.lower is not None:
            report["lower"] = str(result.lower)
        if result.upper is not None:
            report["upper"] = str(result.upper)
        if result.prices:
            report["dual"] = _certificate(result, blocks, self.channels)
        if result.modes or result.status == "COMPATIBLE":
            expanded = []
            for m in result.modes:
                axis = [ZERO] * len(self.channels)
                for j, x in zip(blocks[m.sector], m.axis, strict=True):
                    axis[j] = x
                expanded.append(quadratic.Mode(m.sector, tuple(axis), m.strength))
            report["modes"] = [
                {"sector": m.sector, "axis": vector(m.axis), "strength": str(m.strength)}
                for m in expanded
            ]
            report["predictions"] = {r.name: r.predict(expanded) for r in readings}
            if None in report["predictions"].values():
                if self.window is not None:
                    report["status"] = "UNRESOLVED"
                    report["reason"] = "zero_denominator"
                else:
                    report["closure_only"] = True
        self.proof.record(forms, bounds, result, self.window)
        return report

    def test(self, allowed, extra=()):
        readings = [*self.obs, *extra]
        if not self.vertices:
            return self._fixed(allowed, readings)
        # A counterexample must use a *single* composition for all forces.
        # The same dual, by contrast, can be checked at every vertex and
        # then interpolated for the whole product of convex hulls.
        forms = {}
        preferred = {}
        blocks = {}
        for i, vertex in enumerate(self.vertices):
            selected = [vertex[r.name] for r in readings]
            witness = self._fixed(allowed, selected, True)
            if witness:
                return {**witness, "vertex": i}
            current, bounds, directions = _compile(selected, allowed, None)
            for sector, idx in _block(allowed).items():
                key = f"{sector}_{i}"
                forms[key] = current[sector]
                preferred[key] = directions[sector]
                blocks[key] = idx
        relaxed = quadratic.solve(
            forms,
            bounds,
            preferred=preferred,
            steps=self.steps,
            tolerance=self.tolerance,
            target=self.target,
        )
        report = {"readings": [r.name for r in readings], "trace": relaxed.trace, "domain": "hull"}
        if relaxed.status != "BOUNDED":
            # A mixture of corner-specific modes is not a physical witness.
            return {**report, "status": "UNRESOLVED", "reason": "no_common_certificate"}
        relaxed = _compact(relaxed, forms, readings)
        self.proof.record(forms, bounds, replace(relaxed, modes=()), None)
        return {
            **report,
            "status": "BOUNDED",
            "upper": str(relaxed.upper),
            "dual": _certificate(relaxed, blocks, self.channels),
        }

    def minimal(self):
        if len(self.all) > 8 or self.window is None:
            raise ValueError("Для sparse задайте strength и не более восьми пар сектор-канал")
        attempts = []
        complete = True
        minimal = None
        for size in range(len(self.all) + 1):
            if size == 0:
                if self.window[0] > 0 or any(not r.lo <= r.base <= r.hi for r in self.obs):
                    continue
                return {
                    "minimum": 0,
                    "models": [0],
                    "attempts": [
                        {
                            "status": "COMPATIBLE",
                            "modes": [],
                            "support": {},
                            "predictions": {r.name: str(r.base) for r in self.obs},
                            "readings": [r.name for r in self.obs],
                        }
                    ],
                    "complete": True,
                }
            hits = []
            for subset in combinations(self.all, size):
                item = self.test(subset)
                attempts.append(item)
                if item["status"] == "COMPATIBLE":
                    hits.append(len(attempts) - 1)
                if item["status"] == "UNRESOLVED":
                    complete = False
            if hits:
                minimal = (
                    size
                    if all(
                        r["status"] == "EXCLUDED"
                        for r in attempts
                        if sum(map(len, r["support"].values())) < size
                    )
                    else None
                )
                return {
                    "minimum": minimal,
                    "models": hits,
                    "attempts": attempts,
                    "complete": complete,
                }
        return {"minimum": None, "models": [], "attempts": attempts, "complete": complete}

    def design(self, base):
        if self.window is not None:
            raise ValueError("Выбор опыта для ограничения полной силы требует режима без strength")
        sets = [
            (sum(r.cost for r in group), tuple(r.name for r in group), group)
            for k in range(1, len(self.probes) + 1)
            for group in combinations(self.probes, k)
        ]
        cost = 0 if base["status"] == "BOUNDED" else None
        winners = [[]] if cost == 0 else []
        unresolved = [] if base["status"] != "UNRESOLVED" else [0]
        attempts = []
        for price, names, group in sorted(sets):
            if cost is not None and price > cost:
                break
            result = self.test(self.all, group)
            result.update(cost=price, probes=list(names))
            attempts.append(result)
            if result["status"] == "BOUNDED":
                cost = price
                winners.append(list(names))
            if result["status"] == "UNRESOLVED":
                unresolved.append(price)
        return {
            "cost": cost,
            "target": str(self.target) if self.target is not None else None,
            "optimal": cost is not None and not any(x < cost for x in unresolved),
            "complete": not unresolved,
            "winners": winners,
            "attempts": attempts,
        }


def solve(data, *, active=None, proof=None, compiled=None):
    if set(data) - {
        "mediators",
        "channels",
        "composition",
        "conjugates",
        "observations",
        "probes",
        "source_ranges",
    }:
        raise ValueError("Проверьте поля режима mediators")
    channels = data.get("channels")
    if not 1 <= len(symbols(channels)) <= 6:
        raise ValueError("Нужно от одного до шести каналов")
    config = data["mediators"]
    if not isinstance(config, dict) or set(config) - {
        "sectors",
        "steps",
        "strength",
        "target",
        "sparse",
        "tolerance",
    }:
        raise ValueError("Проверьте поля таблицы mediators")
    sectors = config.get("sectors", ["scalar", "vector"])
    if not symbols(sectors) or set(sectors) - {"scalar", "vector"}:
        raise ValueError("Секторы должны быть scalar и/или vector")
    raw = data.get("composition")
    names = [s for s, _ in _table(raw, "composition", 40)]
    symbols(names)
    charges = read_charges(raw, channels, names, {}) if compiled is None else dict(compiled)
    parity = dict.fromkeys(names, ONE)
    for s, base in _table(data.get("conjugates", {}), "conjugates", 40):
        symbols([s])
        if s in charges or base not in names:
            raise ValueError("Сопряжённому телу нужно новое имя и обычный прототип")
        charges[s] = charges[base]
        parity[s] = -ONE
    obs = [
        _parse(k, v, charges, parity, sectors)
        for k, v in _table(data.get("observations"), "observations", 24)
    ]
    probes = [
        _parse(k, v, charges, parity, sectors, True)
        for k, v in _table(data.get("probes", {}), "probes", 6)
    ]
    if not obs or set(data["observations"]).intersection(data.get("probes", {})):
        raise ValueError("Нужны наблюдения и уникальные имена опытов")
    ranges = _table(data.get("source_ranges", {}), "source_ranges", 3)
    used = {
        s
        for k in ("observations", "probes")
        for item in data.get(k, {}).values()
        for s in _weights(item["source"], charges)
    }
    for name, choices in ranges:
        if (
            name not in used
            or name not in names
            or len(symbols(choices)) < 2
            or set(choices) - set(names)
        ):
            raise ValueError("Для каждого меняющегося источника нужны составы вершин")
    aliases = []
    vertices = []
    if ranges:
        keys, choices = zip(*ranges, strict=True)
        for corner in product(*choices):
            if len(aliases) >= 8:
                raise ValueError("Допускается до восьми комбинаций составов")
            vertex = dict(zip(keys, corner, strict=True))
            aliases.append(vertex)
            vertices.append(
                {
                    k: _parse(k, v, charges, parity, sectors, category == "probes", vertex)
                    for category in ("observations", "probes")
                    for k, v in sorted(data.get(category, {}).items())
                }
            )
    search = Search(channels, sectors, obs, probes, config, vertices)
    if active is not None:
        search.all = tuple((s, j) for s, j in search.all if channels[j] in active[s])
        if {s for s, _ in search.all} != set(sectors):
            raise ValueError("Пустой сектор взаимодействий")
    if proof is not None:
        search.proof = proof
    fit = search.test(search.all)
    forms, bounds, _ = _compile([*obs, *probes], search.all, search.window)
    report = {
        "format": FORMAT,
        "sympy": sp.__version__,
        "input": data,
        "channels": channels,
        "mediators": fit,
        "compiled": {
            "order": [r.name for r in [*obs, *probes]],
            "bounds": vector(bounds),
            "forms": {k: [_matrix(a) for a in seq] for k, seq in forms.items()},
        },
    }
    if vertices:
        report["compiled"].pop("forms")
        report["compiled"]["vertices"] = []
        for alias, vertex in zip(aliases, vertices, strict=True):
            corner_forms, _, _ = _compile(list(vertex.values()), search.all, None)
            report["compiled"]["vertices"].append(
                {
                    "sources": alias,
                    "forms": {k: [_matrix(a) for a in seq] for k, seq in corner_forms.items()},
                }
            )
    if type(config.get("sparse", False)) is not bool:
        raise TypeError("sparse должен быть логическим значением")
    if config.get("sparse"):
        report["sparse"] = search.minimal()
    if probes:
        report["design"] = search.design(fit)
    return Run(report, search.proof)


def summary(report):
    fit = report["mediators"]
    print("Общая сила ·", fit["status"], fit.get("lower", ""), fit.get("upper", ""))
    for m in fit.get("modes", []):
        print(m["sector"], "·", m["axis"], "·", m["strength"])
    if "sparse" in report:
        print("Минимум пар сектор-канал ·", report["sparse"]["minimum"])
    if "design" in report:
        plan = report["design"]
        print("Проверенные планы ·", plan["winners"], "· минимум доказан", plan["optimal"])
