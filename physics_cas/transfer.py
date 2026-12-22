"""Transfer a linearized multi-pole force between layered experiments."""

from dataclasses import dataclass
from itertools import combinations

import sympy as sp

from . import line_filter, mixtures, spectra, transfer_lean
from .exchange import Run
from .layered import PI, G, _factors, _number, _rows, decay
from .synthesis import vector
from .validated import ZERO, Unresolved
from .yukawa import _absolute, point, render

Q = sp.Rational


@dataclass(frozen=True)
class Apparatus:
    radius: Q
    sphere: list
    plate: list
    reference: list

    @classmethod
    def read(cls, spec, bodies):
        def layers(key):
            raw = spec[key]
            if not isinstance(raw, list) or not 1 <= len(raw) <= 32:
                raise ValueError("Нужно от 1 до 32 слоёв")
            result = []
            for row in raw:
                if not isinstance(row, list) or len(row) != 3 or row[2] not in bodies:
                    raise ValueError("Задайте толщину, плотность и известный материал")
                h, rho = map(_number, row[:2])
                if min(h, rho) <= 0:
                    raise ValueError("Толщина и плотность должны быть положительными")
                result.append((h, [rho * Q(x) for x in bodies[row[2]]]))
            return result

        radius = _number(spec["radius_nm"])
        sphere = layers("sphere")
        if sum(h for h, _ in sphere) != radius:
            raise ValueError("Слои сферы должны в сумме давать радиус")
        return cls(
            radius, sphere, layers("plate"), layers("reference") if "reference" in spec else []
        )

    def response(self, rate, residue, gap, *, force):
        """Signed channel contraction per unit strength, in mPa or fN."""
        length = 1 / rate

        def project(layers, i, radius=None):
            return _factors([(h, v[i]) for h, v in layers], length, radius)

        left, right = [], []
        for i in range(residue.rows):
            left.append(project(self.sphere, i, self.radius)[1])
            value = project(self.plate, i)[0]
            if self.reference:
                value += -project(self.reference, i)[0]
            right.append(value)
        density = sum(
            (
                a * point(residue[i, j]) * b
                for i, a in enumerate(left)
                for j, b in enumerate(right)
                if residue[i, j]
            ),
            ZERO,
        )
        # R is already divided out of the curved factor. Apply the SI
        # conversion at the end to keep the intermediate intervals narrow.
        result = density * PI * decay(gap * rate)
        if force:
            return result * PI * point(4 * G * self.radius * length**3 / 10**21)
        return result * point(2 * G * length**2 / 10**15)


def _spectrum(base, unit):
    if len(base["spectra"]) != 1 or unit <= 0:
        raise ValueError("Нужны одна наблюдаемая ветвь и положительный масштаб")
    model = base["spectra"][0]
    action = model["action"]
    if action["status"] != "FIXED":
        raise ValueError("Нужно задать параметры действия до переноса")
    poles = {}
    for item in action["solutions"][0]["spectrum"]:
        if item["invisible"]:
            continue
        m = sp.sqrt(Q(item["mass_squared"]))
        if not m.is_Rational or m <= 0:
            raise ValueError("Нужны положительные рациональные массы видимых мод")
        poles[m / unit] = sp.Matrix([[Q(x) for x in row] for row in item["residue"]])
    q = sp.Matrix(list(map(Q, model["vector_couplings"])))
    return poles, Q(model["vector_mass"]) / unit, q


def _fit(data, rate):
    spec = data["transfer"]
    if ("mixtures" in data) == ("fit" in spec):
        raise ValueError("Выберите либо поиск mixtures, либо фиксированную калибровку fit")
    if "fit" in spec:
        fit = spec["fit"]
        if not isinstance(fit, dict) or set(fit) != {"modes", "vector", "offset", "samples"}:
            raise ValueError("Нужны modes, vector, offset и samples")
        modes = _rows(fit["modes"], 2, 0, 4)
        weights = dict(modes)
        if len(weights) != len(modes):
            raise ValueError("Объедините совпадающие скалярные линии")
        rows = _rows(fit["samples"], 3)
        return rows, weights, _number(fit["vector"]), _number(fit["offset"]), None
    problem, _ = mixtures.parse(data["mixtures"])
    if problem.mass != rate or problem.profiles:
        raise ValueError("Проверьте векторную массу и отключите профили в mixtures")
    inverse = mixtures.solve({"mixtures": data["mixtures"]}).report["mixtures"]
    source = inverse.get("threshold", {})
    if "construction" not in source or "claim" not in source:
        raise ValueError("Нет двустороннего сертификата mixtures. Можно задать transfer.fit")
    fit = source["construction"]
    weights = {Q(row["rate"]): Q(row["weight"]) for row in fit["modes"]}
    return problem.rows, weights, Q(fit["vector"]), Q(fit["offset"]), inverse


def _pair_limit(rows, predictions):
    """Necessary gain ceiling for the frozen model even with any offset and sign."""
    options = []
    for i, j in combinations(range(len(rows)), 2):
        x, a, e = rows[i]
        y, b, f = rows[j]
        diff = _absolute(predictions[i] + -predictions[j])
        if diff.lo > 0:
            bound = point(abs(a - b) + e + f) * diff.inverse()
            options.append((bound.hi, x, y, bound))
    if not options:
        return None
    _, x, y, bound = min(options)
    return {"positions": vector([x, y]), "gain_ceiling": render(bound)}


def _samples(rows):
    if (
        rows[0][0] < 0
        or any(e < 0 for _, _, e in rows)
        or sorted({r[0] for r in rows}) != [r[0] for r in rows]
    ):
        raise ValueError("Нужны возрастающие расстояния и неотрицательные допуски")


def solve(data):
    if not {"channels", "spectra", "currents"} <= set(data):
        raise ValueError("Для переноса нужны channels, spectra и currents")
    spec = data["transfer"]
    required = {"unit_nm", "calibration", "test"}
    if not isinstance(spec, dict) or not required <= set(spec) <= required | {"fit"}:
        raise ValueError("Нужны unit_nm, calibration, test и при необходимости fit")
    train, test = spec["calibration"], spec["test"]
    geometry = {"radius_nm", "sphere", "plate"}
    keys = geometry | {"samples", "spread", "padding_fN", "min_abs_gain"}
    if (
        not isinstance(train, dict)
        or set(train) != geometry
        or not isinstance(test, dict)
        or not keys <= set(test) <= keys | {"reference", "drift_degree"}
    ):
        raise ValueError("Проверьте поля calibration и test")
    base = spectra.solve({k: v for k, v in data.items() if k not in {"mixtures", "transfer"}})
    output = base.report
    output["input"] = data
    poles, rate, charge = _spectrum(output, _number(spec["unit_nm"]))
    apparatus = [Apparatus.read(s, output["bodies"]) for s in (train, test)]
    samples, weights, v, offset, source = _fit(data, rate)
    _samples(samples)
    if set(weights) != set(poles) or min([v, *weights.values()]) <= 0:
        raise ValueError("Укажите положительный вес каждой видимой линии действия")
    spread, pad, gain = map(_number, (test["spread"], test["padding_fN"], test["min_abs_gain"]))
    if min(spread, pad, gain) < 0:
        raise ValueError("Масштабы ошибок и минимальный модуль усиления неотрицательны")
    raw = _rows(test["samples"], 3, 2, 64)
    _samples(raw)
    rows = [(x, y, spread * sd + pad) for x, y, sd in raw]
    degree = test.get("drift_degree", 0)
    start, first = samples[0][0], rows[0][0]
    result = {"calibration": [], "poles": [], "predictions": [], "calibration_offset": str(offset)}
    output["transfer"] = result
    if source:
        result["inverse"] = {k: source["threshold"][k] for k in ("claim", "construction")}
    fit = [point(offset) for _ in samples]
    predictions = [ZERO for _ in rows]

    def project(m, residue, amplitude, kind):
        p = apparatus[0].response(m, residue, start, force=False)
        f = apparatus[1].response(m, residue, first, force=True)
        if p.lo <= 0:
            raise Unresolved("Положительный отклик калибровки не подтверждён")
        strength = point(abs(amplitude)) * p.inverse()
        ratio = f * p.inverse()
        y0 = point(amplitude) * ratio
        result["poles"].append(
            {
                "kind": kind,
                "range_nm": str(1 / m),
                "signed_mPa": str(amplitude),
                "strength": render(strength),
                "pressure_per_unit": render(p),
                "force_per_unit": render(f),
                "transfer_fN_per_mPa": render(ratio),
                "signed_fN": render(y0),
            }
        )
        for i, (x, _, _) in enumerate(samples):
            fit[i] += point(amplitude) * decay((x - start) * m)
        for i, (x, _, _) in enumerate(rows):
            predictions[i] += y0 * decay((x - first) * m)
        return ratio

    for m, residue in poles.items():
        project(m, residue, weights[m], "scalar")
    ratio = project(rate, charge * charge.T, -v, "vector")
    for (x, y, e), pred in zip(samples, fit, strict=True):
        lo, hi = pred.rational()
        if lo < y - e or hi > y + e:
            raise ValueError(f"Калибровка не подтверждена при {x} нм")
        result["calibration"].append({"nm": str(x), "mPa": render(pred)})
    for (x, _, e), pred in zip(rows, predictions, strict=True):
        result["predictions"].append({"nm": str(x), "half_width": str(e), "fN": render(pred)})
    if degree == 0 and (pair := _pair_limit(rows, predictions)):
        result["fixed"] = {**pair, "incompatible": bool(Q(pair["gain_ceiling"][1]) < gain)}
    audit, bound = line_filter.search(rows, rate, poles, degree)
    result["filter"] = audit
    proof = transfer_lean.TransferProof(base.proof)
    if bound is not None:
        audit["amplitude_ceiling_fN"] = render(bound)
        if _absolute(ratio).lo > 0:
            product = bound * _absolute(ratio).inverse()
            lower = Q(source["threshold"]["claim"]["strict_lower"]) if source else v
            ceiling = product * point(lower).inverse()
            audit.update(
                gain_times_vector_mPa=render(product),
                required_vector_mPa=str(lower),
                gain_ceiling=render(ceiling),
                incompatible=bool(ceiling.rational()[1] < gain),
            )
            if gain:
                audit["vector_ceiling_mPa"] = render(product * point(gain).inverse())
        if len(poles) == 2 and degree == 0:
            trial = audit["trials"][audit["choice"]]
            selected = [r for r in rows if str(r[0]) in trial["positions"]]
            try:
                audit["lean"] = proof.certify(
                    data, selected, sorted(poles), rate, gain, source, apparatus, charge
                )
            except Unresolved:
                audit["lean"] = {"status": "UNRESOLVED"}
    return Run(output, proof)


def summary(report):
    result = report["transfer"]
    for pole in result["poles"]:
        print(
            pole["kind"],
            pole["range_nm"],
            "нм ·",
            pole["signed_mPa"],
            "мПа →",
            sp.N(Q(pole["signed_fN"][0]), 8),
            "фН",
        )
    audit = result["filter"]
    print("Фильтр ·", audit["status"])
    if audit["status"] == "BOUNDED":
        print(
            "Выбранные расстояния, нм ·", ", ".join(audit["trials"][audit["choice"]]["positions"])
        )
    if "gain_ceiling" in audit:
        print("Верхняя оценка |g| ≈", sp.N(Q(audit["gain_ceiling"][1]), 10))
        print(
            "Несовместимо при заданных допусках и минимальном |g|"
            if audit["incompatible"]
            else "Несовместимость не установлена"
        )
    if "lean" in audit:
        print("Область сертификата Lean ·", audit["lean"]["status"])
