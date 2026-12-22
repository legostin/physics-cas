"""Infer ratios of matter and vector couplings from several force experiments."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

import sympy as sp

from . import portal_search, spectra, spectral_action
from .exchange import FORMAT, Run
from .layered import _number, _rows, decay
from .quadratic import squares
from .synthesis import vector
from .transfer import Apparatus, _samples
from .validated import ZERO
from .yukawa import point

Q = sp.Rational


@dataclass
class Experiment:
    device: Apparatus
    force: bool
    rows: list
    signs: tuple
    degree: int
    inverse: tuple
    max_drift: Q | None


def _device(spec, bodies):
    required = {"radius_nm", "sphere", "plate", "samples", "kind"}
    if not isinstance(spec, dict) or not required <= set(spec) <= required | {
        "reference",
        "spread",
        "padding",
        "sign",
        "min_abs_gain",
        "max_abs_gain",
        "drift_degree",
        "max_drift",
    }:
        raise ValueError("Проверьте поля установки")
    if spec["kind"] not in ("pressure", "force"):
        raise ValueError("Укажите pressure или force")
    rows = _rows(spec["samples"], 3, 2, 64)
    _samples(rows)
    spread, pad, minimum = (
        _number(spec.get(k, x))
        for k, x in (("spread", "1"), ("padding", "0"), ("min_abs_gain", "1"))
    )
    if min(spread, pad) < 0 or minimum <= 0:
        raise ValueError("Проверьте допуски и чувствительность")
    rows = [(x, y, sd * spread + pad) for x, y, sd in rows]
    if "max_abs_gain" in spec:
        maximum = _number(spec["max_abs_gain"])
        if maximum < minimum:
            raise ValueError("Проверьте границы усиления")
        inverse = (1 / maximum, 1 / minimum)
    elif "min_abs_gain" in spec:
        inverse = (sp.S.Zero, 1 / minimum)
    else:
        inverse = (sp.S.One, sp.S.One)
    # If every band contains zero, reducing |g| to its minimum and
    # rescaling the free background preserves every feasible signal.
    if all(abs(y) <= e for _, y, e in rows):
        inverse = (inverse[1], inverse[1])
    degree, sign = spec.get("drift_degree", 0), spec.get("sign", 1)
    cap = _number(spec["max_drift"]) if "max_drift" in spec else None
    if cap is not None and cap < 0:
        raise ValueError("Допуск на изменение фона должен быть неотрицательным")
    if type(degree) is not int or not -1 <= degree <= 4 or type(sign) is not int or abs(sign) > 1:
        raise ValueError("Задайте степень фона от −1 до 4 и знак −1, 0 или 1")
    return Experiment(
        Apparatus.read(spec, bodies),
        spec["kind"] == "force",
        rows,
        (sign,) if sign else (1, -1),
        degree,
        inverse,
        cap,
    )


def _operators(data, unit):
    if not {"channels", "currents", "spectra"} <= set(data) or not isinstance(
        data["spectra"], dict
    ):
        raise ValueError("Нужны channels, currents и spectra")
    if "design" in data["spectra"]:
        raise ValueError("Укажите измерения в portals.experiments")
    base, vac, models = spectra.compile_action({k: v for k, v in data.items() if k != "portals"})
    labels = vac.variables
    n = len(labels)
    if len(models) != 1 or not 1 <= n <= 4:
        raise ValueError("Нужны одна наблюдаемая ветвь и от 1 до 4 параметров связи")
    model, q, mass = models[0]
    if any(vac.gradient) or vac.hessian.free_symbols or squares(vac.hessian)[1] is not None:
        raise ValueError("Нужен фиксированный устойчивый спектр в стационарной точке")
    charges = vac.charges
    if any(charges.xreplace(dict.fromkeys(labels, sp.S.Zero))):
        raise ValueError("Производные массы должны быть однородны по искомым коэффициентам")
    blocks = [charges.diff(z) for z in labels]
    if sp.Matrix.hstack(*(a.reshape(len(a), 1) for a in blocks)).rank() != n:
        raise ValueError("Уберите линейно зависимые операторы")
    # Polarize all residues in one generalized eigenproblem. The i,j
    # block is B_iᵀ P_m K⁻¹ B_j (including repeated eigenvalues).
    modes = spectral_action._modes(vac.kinetic, vac.hessian, sp.Matrix.hstack(*blocks))
    size = q.rows
    poles = {}
    for root, _, record in modes:
        if record["invisible"]:
            continue
        m = sp.sqrt(root)
        if not m.is_Rational or m <= 0:
            raise ValueError("Нужны положительные рациональные массы видимых мод")
        matrix = sp.Matrix([[Q(z) for z in r] for r in record["residue"]])
        forms = {}
        for i, j in combinations_with_replacement(range(n), 2):
            block = matrix[i * size : (i + 1) * size, j * size : (j + 1) * size]
            forms[i, j] = (block + block.T) / 2
        poles[m / unit] = forms
    model.update(
        parameters=vector(labels),
        kinetic=spectral_action.rows(vac.kinetic),
        hessian=spectral_action.rows(vac.hessian),
        operators=[spectral_action.rows(a) for a in blocks],
        spectrum=[r for _, _, r in modes],
    )
    return base, model, poles, mass / unit, q * q.T


def _box(x):
    # Outward decimal compression controls integer growth in the exact LP.
    l, u = x.rational()
    den = 10**15
    return (F(int(sp.floor(l * den)), den), F(int(sp.ceiling(u * den)), den))


def _project(devices, poles, rate, residue, scale):
    def response(d, m, mat):
        first = d.rows[0][0]
        base = d.device.response(m, mat, first, force=d.force) * point(scale)
        return [base * decay(m * (z - first)) for z, _, _ in d.rows]

    scalar = {}
    for key in next(iter(poles.values())):
        series = []
        for d in devices:
            modes = [response(d, m, forms[key]) for m, forms in poles.items()]
            if not series:
                initial = [r[0] for r in modes]
            series.append([sum(col, ZERO) for col in zip(*modes, strict=True)])
        scalar[key] = (series, initial)
    return scalar, [[-x for x in response(d, rate, residue)] for d in devices]


def _problem(devices, signs, projected, target, positive, n):
    scalar, vec = projected

    def column(series, initial, vector_mode=False):
        result = []
        for sign, readings in zip(signs, series, strict=True):
            for value in readings:
                a = value if sign == 1 else -value
                result.extend((_box(a), _box(-a)))
        result.append(_box(ZERO if vector_mode else series[0][-1] + -series[0][0]))
        if positive:
            result.extend(_box(-x) for x in initial)
        return tuple(result)

    labels = []
    rows = []
    for j, (d, sign) in enumerate(zip(devices, signs, strict=True)):
        l, h = map(F, d.inverse)
        variable = l != h
        for i, (x, y, e) in enumerate(d.rows):
            t = F((x - d.rows[0][0]) / (d.rows[-1][0] - d.rows[0][0]))
            for orient in (1, -1):
                row = {}
                bound = F(e + orient * y)
                if variable:
                    row[f"gain{j}"] = -bound
                else:
                    row["inverse"] = -bound * h
                for k in range(d.degree + 1):
                    row[f"b{j}.{k}+"] = orient * t**k
                    row[f"b{j}.{k}-"] = -orient * t**k
                labels.append(f"{j}.{i}." + ("hi" if orient == 1 else "lo"))
                rows.append(row)
    labels.append("target")
    rows.append({"inverse": F(target)})
    initial = scalar[0, 0][1]
    if positive:
        for k in range(len(initial)):
            rows.append({})
            labels.append(f"positive{k}")
    extra = []
    for j, d in enumerate(devices):
        l, h = map(F, d.inverse)
        if l != h:
            rows.extend([{"inverse": -h, f"gain{j}": 1}, {"inverse": l, f"gain{j}": -1}])
            labels.extend([f"gain{j}.hi", f"gain{j}.lo"])
            extra.extend([(F(0), F(0))] * 2)
        if d.max_drift is not None and d.degree > 0:
            for i, (x, _, _) in enumerate(d.rows[1:], 1):
                t = F((x - d.rows[0][0]) / (d.rows[-1][0] - d.rows[0][0]))
                for orient in (1, -1):
                    row = (
                        {f"gain{j}": -F(d.max_drift)}
                        if l != h
                        else {"inverse": -h * F(d.max_drift)}
                    )
                    for k in range(1, d.degree + 1):
                        row[f"b{j}.{k}+"] = orient * t**k
                        row[f"b{j}.{k}-"] = -orient * t**k
                    rows.append(row)
                    labels.append(f"drift{j}.{i}.{orient}")
                    extra.append((F(0), F(0)))
    names = sorted({k for row in rows for k in row})
    return portal_search.Problem(
        n,
        {key: column(*coeff) + tuple(extra) for key, coeff in scalar.items()},
        column(vec, [ZERO] * len(initial), True) + tuple(extra),
        {name: tuple(row.get(name, F(0)) for row in rows) for name in names},
        labels,
    )


def compile_model(data):
    spec = data["portals"]
    required = {"unit_nm", "target", "experiments"}
    if not isinstance(spec, dict) or not required <= set(spec) <= required | {
        "tolerance",
        "splits",
        "positive",
        "strength_unit",
        "integer_limit",
    }:
        raise ValueError("Нужны unit_nm, target и experiments")
    unit, target = _number(spec["unit_nm"]), _number(spec["target"])
    scale = _number(spec.get("strength_unit", "1"))
    tolerance = F(_number(spec.get("tolerance", "0.00001")))
    steps = spec.get("splits", 32)
    limit = spec.get("integer_limit", 0)
    if type(limit) is not int or not 0 <= limit <= 512:
        raise ValueError("Предел целочисленного поиска от 0 до 512")
    positive = spec.get("positive", True)
    raw = spec["experiments"]
    if (
        min(unit, target, scale, tolerance) <= 0
        or type(steps) is not int
        or not 0 <= steps <= 256
        or type(positive) is not bool
        or not isinstance(raw, list)
        or not 1 <= len(raw) <= 6
    ):
        raise ValueError("Проверьте масштабы, число опытов и бюджет разбиений")
    base, model, poles, rate, residue = _operators(data, unit)
    bodies = base.report.get("bodies", {})
    devices = [_device(r, bodies) for r in raw]
    if sum(len(d.rows) for d in devices) > 80 or sum(len(d.signs) == 2 for d in devices) > 3:
        raise ValueError("Допустимы до 80 точек и 3 неизвестных знаков")
    projected = _project(devices, poles, rate, residue, scale)
    tasks = {
        ",".join(map(str, signs)): _problem(
            devices, signs, projected, target, positive, len(model["parameters"])
        )
        for signs in product(*(d.signs for d in devices))
    }
    report = {
        "format": FORMAT,
        "sympy": sp.__version__,
        "input": data,
        "bodies": bodies,
        "currents": base.report["currents"],
        "portals": {"model": model, "branches": {}},
    }
    return report, tasks, tolerance, steps


def prediction(report, problem, signs, integer):
    """Recover amplitudes, backgrounds and indications in instrument units."""
    a, b, w = integer["coefficients"]
    spec = report["input"]["portals"]
    fit = {k: F(v) for k, v in integer["fit"].items()}
    inv = fit["inverse"]
    factor = F(_number(spec.get("strength_unit", "1"))) / inv
    result = {"strength": str(factor), "curves": []}
    data = portal_search.combine(problem.scalar, (F(a), F(b)), (F(a), F(b)))
    offset = 0
    for j, (sign, raw) in enumerate(zip(signs.split(","), spec["experiments"], strict=True)):
        d = _device(raw, report["bodies"])
        h = fit.get(f"gain{j}", inv * F(d.inverse[1]))
        poly = [
            (fit.get(f"b{j}.{k}+", 0) - fit.get(f"b{j}.{k}-", 0)) / h for k in range(d.degree + 1)
        ]
        points = []
        for i, (x, center, e) in enumerate(d.rows):
            t = F((x - d.rows[0][0]) / (d.rows[-1][0] - d.rows[0][0]))
            drift = sum((v * t**k for k, v in enumerate(poly)), F(0))
            idx = 2 * (offset + i)
            values = [
                (s + w * w * v) / h for s, v in zip(data[idx], problem.vector[idx], strict=True)
            ]
            observed = [v + drift for v in values]
            if not F(center - e) <= observed[0] <= observed[1] <= F(center + e):
                raise ArithmeticError("Ошибка перевода к показаниям прибора")
            points.append(
                {
                    "nm": str(x),
                    "signal": vector(values),
                    "background": str(drift),
                    "reading": vector(observed),
                }
            )
        offset += len(d.rows)
        result["curves"].append(
            {"gain": str(int(sign) * inv / h), "polynomial": vector(poly), "samples": points}
        )
    result["scalar_drop"] = vector([-v / inv for v in reversed(data[2 * offset])])
    return result


def solve(data):
    report, tasks, tolerance, steps = compile_model(data)
    for sign, problem in tasks.items():
        result = portal_search.solve(
            problem, tolerance, steps, data["portals"].get("integer_limit", 0)
        )
        if result.get("integer", {}).get("status") == "MINIMUM":
            result["prediction"] = prediction(report, problem, sign, result["integer"])
        report["portals"]["branches"][sign] = result
    from .portals_lean import proof

    return Run(report, proof(report, tasks))


def summary(report):
    for signs, result in report["portals"]["branches"].items():
        print("Знаки", signs, "·", result["status"], "· разбиений", result["splits"])
        if "outer" in result:
            print(
                "Внешние границы отношения квадратов связей ≈",
                *[sp.N(Q(x), 9) for x in result["outer"]],
            )
        if "inner" in result:
            print("Подтверждённых интервалов ·", len(result["inner"]))
            for pair in result["inner"][:5]:
                print("  ≈", *[sp.N(Q(x), 9) for x in pair])
        if triple := result.get("integer", {}).get("coefficients"):
            print("Целые связи с минимумом |a|+|b| ·", " ∶ ".join(map(str, triple)))
            for i, curve in enumerate(result["prediction"]["curves"], 1):
                background = [Q(row["background"]) for row in curve["samples"]]
                drift = max(abs(v - background[0]) for v in background)
                print(
                    "  Прибор",
                    i,
                    "· усиление ≈",
                    sp.N(Q(curve["gain"]), 8),
                    "· изменение фона ≈",
                    sp.N(drift, 8),
                )
        claims = result.get("lean", {})
        if "excluded_roots" in claims:
            print("Сертификат Lean · противоречие для исходных областей")
        elif "fit" in claims:
            print("Сертификат Lean · подстановка выбранных целых связей")
        else:
            print("Для этой ветви численного сертификата Lean нет")
