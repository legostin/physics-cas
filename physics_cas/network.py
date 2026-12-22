"""Joint inference with signed sources and shared composition calibrations."""

from dataclasses import dataclass
from itertools import combinations

import sympy as sp

from . import gram
from .bands import ONE, ZERO, Band, dot, scale, unit
from .exchange import FORMAT, Run, _bounds, _reading, _table
from .exchange_lean import ExchangeProof
from .expressions import Expressions, symbols
from .identities import Unresolved
from .materials import compile_materials
from .matter import Mode, difference, read_charges
from .strict import Edge, Segment, StrictRegion, merge
from .synthesis import vector
from .synthesis_lean import _real


@dataclass(frozen=True)
class Probe:
    name: str
    weights: dict
    band: Band
    calibration: str | None

    def describe(self):
        return {
            "weights": {s: str(v) for s, v in self.weights.items()},
            "row": vector(self.band.row),
            "calibration": self.calibration,
        }


def _probe(name, item, channels, materials, charges, scales, forecast=False):
    if not isinstance(item, dict):
        raise TypeError("Для опыта нужна таблица")
    source = item.get("source")
    if isinstance(source, str):
        source = {source: "1"}
    entries = _table(source, "source", len(charges))
    if not entries or set(source) - set(charges):
        raise ValueError("Укажите известные источники")
    weights = {s: Expressions(()).parse(v) for s, v in entries}
    if not all(weights.values()):
        raise ValueError("Удалите нулевые веса источников")
    if "contrast" in item:
        symbols([name])
        if set(item) - {"source", "contrast", "omit" if forecast else "band"}:
            raise ValueError("Для contrast нельзя указывать дополнительные каналы")
        pair = item["contrast"]
        if len(symbols(pair)) != 2 or set(pair) - set(charges):
            raise ValueError("Нужна пара составов из composition")
        row = scale(difference(*(charges[s] for s in pair)), 1000)
        bounds = (ZERO, ZERO) if forecast else _bounds(item.get("band"))
        band = Band(row, *bounds)
    else:
        band = _reading(
            name, {**item, "source": next(iter(weights))}, channels, forecast, materials
        ).band
    cal = None
    if "clock" in item:
        active = {c for c, x in zip(channels, band.row, strict=True) if x}
        if active.intersection(scales):
            if len(active) != 1:
                raise ValueError("Для часов с калибровкой нужен один активный канал")
            cal = active.pop()
    return Probe(name, weights, band, cal)


class Chart:
    """Homogenize each clock ratio by fixing its own positive denominator to 1.

    Variables are scaled nominal responses t*p_s, then t and t*lambda_i.
    Keeping a single column for lambda_i ties all experiments together.
    """

    def __init__(self, charges, channels, scales, observations, calibration):
        self.charges = charges
        self.channels = channels
        self.scales = scales
        self.observations = observations
        self.n = len(channels)
        self.m = len(charges)
        self.base = self.n * self.m
        self.size = self.base + 1 + len(scales)
        self.denom = {k: unit(self.size, self.base + i) for i, k in enumerate([None, *scales])}
        self.anchor = unit(self.m, 0)
        self.q0 = next(iter(charges.values()))
        self.bands = [Band(self.denom[calibration], ONE, ONE)]
        self.cuts = []
        for name, (lo, hi) in scales.items():
            self.bound(self.denom[name], lo, hi, None)
        for obs in observations:
            b = obs.band
            self.bound(self.row(obs), b.lo, b.hi, obs.calibration)
        # Enforce exact affine dependencies even for distinct sources
        # with coinciding or collinear compositions.
        d = sp.Matrix(list(charges.values())).T.col_join(sp.ones(1, self.m))
        pivots = d.rref()[1]
        for v in d.nullspace():
            for i in range(self.n):
                self.equal(self.form(v, unit(self.n, i)))
        self.basis = [difference(unit(self.m, i), self.anchor) for i in pivots[1:]]
        for a, b in combinations(self.basis, 2):
            self.equal(difference(self.form(a, self.delta(b)), self.form(b, self.delta(a))))

    def equal(self, row):
        self.bands.append(Band(row, ZERO, ZERO))

    def bound(self, row, lo, hi, cal):
        upper = difference(row, scale(self.denom[cal], hi))
        if lo == hi:
            self.equal(upper)
        else:
            self.cuts.extend([(upper, ZERO), (difference(scale(self.denom[cal], lo), row), ZERO)])

    def form(self, weights, row):
        return tuple(w * x for w in weights for x in row) + (ZERO,) * (self.size - self.base)

    def row(self, probe):
        return self.form([probe.weights.get(s, ZERO) for s in self.charges], probe.band.row)

    def delta(self, weights):
        return gram.combination(weights, self.charges.values())

    def target(self, probe, all_charges):
        if self.charges.keys() >= probe.weights.keys():
            return self.row(probe), {}
        total = sum(probe.weights.values())
        h = difference(
            gram.combination(probe.weights.values(), [all_charges[s] for s in probe.weights]),
            scale(self.q0, total),
        )
        row = probe.band.row
        result = gram.unmeasured(self.charges, h, row)
        if "rays" in result:
            return None, result
        direct = self.form(self.anchor, scale(row, total))
        extra = self.form(result["weights"], result["row"])
        return difference(direct, scale(extra, -ONE)), {
            "swap": result["swap"],
            "row": vector(result["row"]),
            "weights": vector(result["weights"]),
            "anchor_weight": str(total),
        }

    def reconstruct(self, z, proof, all_charges, probe):
        t = z[self.base]
        if t <= 0:
            raise ArithmeticError("Неположительный масштаб")
        lambdas = {c: dot(self.denom[c], z[: self.size]) / t for c in self.scales}
        nominal = {
            s: scale(z[i * self.n : (i + 1) * self.n], ONE / t) for i, s in enumerate(self.charges)
        }
        modes = gram.factors(self.charges, nominal)
        if isinstance(modes, gram.Obstruction):
            return modes
        factors = [lambdas.get(c, ONE) for c in self.channels]
        physical = tuple(
            Mode(
                tuple(x / l for x, l in zip(m.axis, factors, strict=True)),
                m.universal,
                m.denominator,
            )
            for m in modes
        )
        actual = {
            s: tuple(x * l for x, l in zip(q, factors, strict=True)) for s, q in all_charges.items()
        }
        points = {s: gram.response(physical, q) for s, q in actual.items()}
        recovered = {
            s: tuple(x * l for x, l in zip(p, factors, strict=True)) for s, p in points.items()
        }
        if any(recovered[s] != v for s, v in nominal.items()):
            raise ArithmeticError("Калибровка изменила наблюдаемый отклик")

        def predict(r):
            p = gram.combination(r.weights.values(), [recovered[s] for s in r.weights])
            return dot(p, r.band.row) / lambdas.get(r.calibration, ONE)

        values = {r.name: predict(r) for r in self.observations}
        if any(not r.band.lo <= values[r.name] <= r.band.hi for r in self.observations):
            raise ArithmeticError("Модель не прошла проверку наблюдений")
        proof.modes(actual, points, physical, dict.fromkeys(actual, ()))
        checks = []
        for k, (lo, hi) in self.scales.items():
            checks.append(f"{_real(lo)} ≤ {_real(lambdas[k])} ∧ {_real(lambdas[k])} ≤ {_real(hi)}")
        for r in [*self.observations, *([probe] if probe else [])]:
            # Use physical responses from proof.modes. Fall and response
            # rows act on nominal coordinates, calibrated clocks divide
            # by the matching scale factor again.
            terms = [
                f"{_real(w)} * {_real(a)} * {_real(lam)} * {_real(x)}"
                for s, w in r.weights.items()
                for a, lam, x in zip(r.band.row, factors, points[s], strict=True)
                if a
            ]
            y = _real(predict(r))
            checks.append(
                f"({' + '.join(terms) or '0'}) / {_real(lambdas.get(r.calibration, ONE))} = {y}"
            )
            if r is not probe:
                checks.append(f"{_real(r.band.lo)} ≤ {y} ∧ {y} ≤ {_real(r.band.hi)}")
        proof.claim(" ∧\n  ".join(checks), "norm_num")
        result = {
            "scales": {c: str(x) for c, x in lambdas.items()},
            "modes": [m.describe() for m in physical],
            "observations": {k: str(v) for k, v in values.items()},
            "nominal": {s: vector(p) for s, p in nominal.items()},
        }
        if probe:
            result["prediction"] = str(predict(probe))
        return result


class Search:
    """Refine a linear relaxation by necessary, exhaustive Gram tests."""

    def __init__(self, chart, all_charges, budget, proof, probe=None):
        self.chart = chart
        self.all_charges = all_charges
        self.budget = budget
        self.proof = proof
        self.probe = probe
        self.segments = []
        self.unknown = False
        self.trace = []
        self.example = None
        self.row, self.mapping = chart.target(probe, all_charges) if probe else (None, {})

    def split(self, w, bands, strict):
        c = self.chart
        h = c.delta(w)
        # Either h·Δp > 0, or every field has h·d = 0, so both
        # Δp = 0 and h·p_anchor = 0.
        flat = [c.form(w, unit(c.n, i)) for i in range(c.n)] + [c.form(c.anchor, h)]
        self.visit([*bands, *(Band(row, ZERO, ZERO) for row in flat)], strict)
        if self.row is not None or self.example is None:
            self.visit(bands, [*strict, (scale(c.form(w, h), -ONE), ZERO)])

    def check(self, z):
        return self.chart.reconstruct(z, self.proof, self.all_charges, self.probe)

    def visit(self, bands, strict):
        c = self.chart
        node = {}
        self.trace.append(node)
        try:
            region = StrictRegion(c.size, bands, c.cuts, strict, self.proof)
            node["linear"] = region.report
            if region.point is None:
                return
            witness = self.check(region.point[:-1])
            if isinstance(witness, gram.Obstruction):
                failure = witness
            else:
                node["model"] = witness
                if self.example is None or len(witness["modes"]) < len(self.example["modes"]):
                    self.example = witness
                if self.row is None:
                    return
                seg, record = region.project(self.row)
                node["projection"] = record
                for label, edge in (("lower", seg.lower), ("upper", seg.upper)):
                    if not edge.included:
                        continue
                    cert = record["certificates"][label]
                    point = cert["face"]["point"] if "face" in cert else cert["closure"]
                    model = self.check(tuple(map(sp.Rational, point[:-1])))
                    if isinstance(model, gram.Obstruction):
                        failure = model
                        break
                    if sp.Rational(model["prediction"]) != edge.value:
                        raise ArithmeticError("Граница не совпала с восстановленным прогнозом")
                    cert["model"] = model
                else:
                    # In higher rank a ray or open end of the relaxation
                    # need not be approachable by physical models.
                    if len(c.basis) > 1 and not (seg.lower.included and seg.upper.included):
                        node["unknown"] = "open_or_infinite"
                        self.unknown = True
                    else:
                        self.segments.append(seg)
                    return
        except Unresolved as exc:
            node["unknown"] = str(exc)
            self.unknown = True
            return
        if failure.kind == "reciprocity" or len(c.basis) <= 1:
            raise ArithmeticError("Линейные ограничения пропустили нарушение")
        node.update(violation=failure.kind, weights=vector(failure.weights))
        if not self.budget:
            node["unknown"] = "budget"
            self.unknown = True
            return
        self.budget -= 1
        self.split(failure.weights, bands, strict)

    def hidden(self):
        c = self.chart
        out = {}
        for sign, axis in sorted(self.mapping["rays"].items()):
            offset = -dot(axis, c.q0)
            self.proof.shift([], c.charges, axis, offset)
            a = dot(axis, self.probe.band.row)
            b = sum(
                w * (dot(axis, self.all_charges[s]) + offset) for s, w in self.probe.weights.items()
            )
            lam = sp.Rational(self.example["scales"].get(self.probe.calibration, "1"))
            change = a * b / lam
            if sign * change <= 0:
                raise ArithmeticError("Неверный знак скрытой моды")
            self.proof.claim(
                f"0 < {_real(sign)} * {_real(a)} * {_real(b)} / {_real(lam)}", "norm_num"
            )
            out[str(sign)] = {
                "nominal_axis": vector(axis),
                "universal": str(offset),
                "slope": str(change),
            }
        return out

    def run(self):
        c = self.chart
        result = {"source_order": list(c.charges), "affine_rank": len(c.basis), "trace": self.trace}
        if self.probe is None and all(r.band.lo <= 0 <= r.band.hi for r in c.observations):
            self.example = self.check(
                (ZERO,) * c.base + (ONE,) + tuple(lo for lo, _ in c.scales.values())
            )
        elif len(c.basis) == 1:
            result["split"] = vector(c.basis[0])
            self.split(c.basis[0], c.bands, [])
        else:
            self.visit(c.bands, [])
        if self.example is None:
            result["status"] = "UNRESOLVED" if self.unknown else "INCOMPATIBLE"
            return result
        result["example"] = self.example
        if self.probe is None:
            result["status"] = "COMPATIBLE"
            # With all nominal responses fixed, their rank is the global
            # minimum. Otherwise a witness only supplies an upper bound.
            eq = sp.Matrix([b.row for b in c.bands])
            if not self.example["modes"] or all(not any(v[: c.base]) for v in eq.nullspace()):
                result["minimum"] = len(self.example["modes"])
            return result
        if self.row is None:
            result["rays"] = self.hidden()
            if len(result["rays"]) == 1:
                result["status"] = "ONE_SIDED_RAY"
                return result
            self.segments = [Segment(Edge(None, False), Edge(None, False))]
        else:
            result["mapping"] = self.mapping
            result["objective"] = vector(self.row)
            if self.unknown:
                result["status"] = "UNRESOLVED"
                return result
        result.update(status="EXACT", intervals=[s.describe() for s in merge(self.segments)])
        return result


def solve(data):
    if set(data) - {"channels", "materials", "composition", "network", "observations", "forecasts"}:
        raise ValueError("Проверьте поля режима network")
    channels = data.get("channels")
    if not 1 <= len(symbols(channels)) <= 8:
        raise ValueError("Ожидается от одного до восьми каналов")
    config = data["network"]
    if not isinstance(config, dict) or set(config) - {"scales", "budget"}:
        raise ValueError("В network допустимы scales и budget")
    budget = config.get("budget", 12)
    if type(budget) is not int or not 0 <= budget <= 48:
        raise ValueError("Бюджет разбиений должен быть целым от 0 до 48")
    scales = {c: _bounds(b) for c, b in _table(config.get("scales", {}), "scales", len(channels))}
    if set(scales) - set(channels) or any(lo <= 0 for lo, _ in scales.values()):
        raise ValueError("Нужны положительные масштабы известных каналов")
    materials = compile_materials(data["materials"], channels) if "materials" in data else {}
    raw = data.get("composition")
    names = [s for s, _ in _table(raw, "composition", 16)]
    symbols(names)
    charges = read_charges(raw, channels, names, materials)
    obs = {
        k: _probe(k, v, channels, materials, charges, scales)
        for k, v in _table(data.get("observations"), "observations", 32)
    }
    proof = ExchangeProof()

    def run(omit, forecast=None):
        selected = [r for k, r in obs.items() if k not in omit]
        if not selected:
            raise ValueError("Нужно сохранить хотя бы одно наблюдение")
        measured = {s: q for s, q in charges.items() if any(s in r.weights for r in selected)}
        chart = Chart(
            measured, channels, scales, selected, forecast.calibration if forecast else None
        )
        return Search(chart, charges, budget, proof, forecast).run()

    fit = run([])
    report = {
        "format": FORMAT,
        "sympy": sp.__version__,
        "input": data,
        "channels": channels,
        "source_order": fit["source_order"],
        "source_charges": {s: vector(q) for s, q in charges.items()},
        "rows": {k: r.describe() for k, r in obs.items()},
        "network": fit,
        "forecasts": {},
        "links": [],
    }
    if materials:
        report["materials"] = {k: vector(q) for k, q in materials.items()}
    groups = {}
    for k, v in _table(data.get("forecasts", {}), "forecasts", 16):
        p = _probe(k, v, channels, materials, charges, scales, True)
        omit = v.get("omit", [])
        symbols(omit)
        if set(omit) - set(obs):
            raise ValueError("Неизвестное наблюдение в omit")
        report["forecasts"][k] = {**p.describe(), **run(omit, p)}
        if "rays" in report["forecasts"][k]:
            key = tuple(sorted(omit)), tuple(p.weights.items()), p.calibration
            groups.setdefault(key, []).append(p)
    for (omit, weights, cal), probes in groups.items():
        if len(probes) < 2:
            continue
        sources = report["forecasts"][probes[0].name]["source_order"]
        measured = {s: charges[s] for s in sources}
        for coeff, row in gram.links(measured, [p.band.row for p in probes]):
            link = Probe("link", dict(weights), Band(row, ZERO, ZERO), cal)
            proof.relation([*probes, link], (*coeff, -ONE))
            report["links"].append(
                {
                    **link.describe(),
                    "coefficients": {
                        p.name: str(v) for p, v in zip(probes, coeff, strict=True) if v
                    },
                    "omit": list(omit),
                    **run(omit, link),
                }
            )
    return Run(report, proof)
