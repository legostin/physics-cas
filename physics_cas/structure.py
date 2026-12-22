"""Select the complexity of a static action from response samples alone."""

from itertools import combinations_with_replacement

import sympy as sp

from . import dressing
from .exchange import FORMAT, Run
from .expressions import symbols
from .layered import _number, _row, _rows
from .realization import Sample, kernel, realize
from .structure_lean import StructureProof
from .synthesis import vector


def _symmetric(q, entries):
    out = sp.zeros(q)
    for (i, j), y in zip(combinations_with_replacement(range(q), 2), entries, strict=True):
        out[i, j] = out[j, i] = y
    return out


def read(data):
    if set(data) != {"channels", "structure"}:
        raise ValueError("Для поиска нужны только channels и structure")
    q = len(symbols(data["channels"]))
    spec = data["structure"]
    if (
        not 1 <= q <= 4
        or not isinstance(spec, dict)
        or not {"samples"} <= set(spec) <= {"samples", "errors", "degree", "tests"}
    ):
        raise ValueError("Проверьте поля structure и задайте от 1 до 4 каналов")
    degree = spec.get("degree", -1)
    if type(degree) is not int or not -1 <= degree <= 2:
        raise ValueError("Степень контактной части от −1 до 2")
    count = q * (q + 1) // 2
    rows = _rows(spec["samples"], count + 1, degree + 3, min(16, 32 // q + degree + 1))
    errors = (
        _rows(spec["errors"], count, len(rows), len(rows))
        if "errors" in spec
        else [[sp.S.Zero] * count] * len(rows)
    )
    if len({row[0] for row in rows}) != len(rows) or any(row[0] <= 0 for row in rows):
        raise ValueError("Нужны различные положительные квадраты импульсов")
    if any(min(row) < 0 for row in errors):
        raise ValueError("Допуски должны быть неотрицательными")
    samples = [
        Sample(z, _symmetric(q, values), _symmetric(q, err))
        for (z, *values), err in zip(rows, errors, strict=True)
    ]
    return sorted(samples, key=lambda s: s.z), degree


def envelope(samples, x, left, right, budget):
    """Enclose every kernel with at most budget distinct poles, all masses real.

    For D = product(z + mu), D*F interpolates as a polynomial of degree
    < N. Each D(z_i)/D(x) is a common convex mixture of (z_i/x)^k.
    """
    y = [left.dot(s.center * right) for s in samples]
    e = [left.applyfunc(abs).dot(s.error * right.applyfunc(abs)) for s in samples]
    lagrange = [sp.prod((x - t.z) / (s.z - t.z) for t in samples if t.z != s.z) for s in samples]
    rows = [
        [w * (s.z / x) ** k for w, s in zip(lagrange, samples, strict=True)]
        for k in range(budget + 1)
    ]
    return y, e, rows


def limits(values, errors, rows):
    result = []
    for row in rows:
        center = sp.Matrix(row).dot(values)
        width = sp.Matrix(list(map(abs, row))).dot(errors)
        result.append((center - width, center + width))
    return min(v[0] for v in result), max(v[1] for v in result)


def _test(spec, samples, degree, result, poles, contact, proof, models):
    if (
        not isinstance(spec, dict)
        or not {"z", "left", "right"} <= set(spec) <= {"z", "left", "right", "expected", "error"}
        or ("error" in spec and "expected" not in spec)
    ):
        raise ValueError("Проверьте поля отложенного теста")
    x = _number(spec["z"])
    if x <= 0 or any(s.z == x for s in samples):
        raise ValueError("Для прогноза нужен новый положительный квадрат импульса")
    q = samples[0].center.rows
    left, right = (sp.Matrix(_row(spec[k], q)) for k in ("left", "right"))
    value = left.dot(kernel(x, poles, contact, q) * right)
    budget = len(samples) - degree - 1
    weights = envelope(samples, x, left, right, budget)
    lo, hi = limits(*weights)
    if len(poles) <= budget and not lo <= value <= hi:
        raise ArithmeticError("Прогноз вне универсальных границ")
    record = {"z": str(x), "witness": str(value), "pole_cap": budget, "envelope": vector([lo, hi])}
    if not result["minimal_kernel_identified"]:
        proof.mixture(*weights, lo, hi)
    if degree == -1:
        record["single_dressed_pole"] = dressing.extrapolate(samples, x, left, right, proof)
    if "expected" in spec:
        y, e = _number(spec["expected"]), _number(spec.get("error", "0"))
        if e < 0:
            raise ValueError("Отрицательная ошибка теста")
        record["witness_matches"] = bool(abs(value - y) <= e)
        record["excludes_cap"] = bool(hi < y - e or y + e < lo)
    for j, (ratio, core) in enumerate(models):
        step = samples[1].z - samples[0].z
        n = (x - samples[0].z) / step
        target = result["dressing"]["models"][j]["tests"]
        if not n.is_Integer or abs(n) > 64:
            target.append({"z": str(x), "status": "OUTSIDE_GRID"})
            continue
        v = ratio**n * left.dot(kernel(x, core, [], q) * right)
        outcome = {"z": str(x), "prediction": str(v)}
        if "expected" in spec:
            outcome["matches"] = bool(abs(v - y) <= e)
        target.append(outcome)
        proof.dressed_point(j, ratio, n, x, left, right, v)
    return record


def solve(data):
    samples, degree = read(data)
    result, poles, contact = realize(samples, degree)
    proof = StructureProof()
    proof.training(samples, result)
    result["dressing"], models = dressing.search(samples, degree)
    for j, model in enumerate(result["dressing"].get("models", [])):
        proof.dressed(j, samples, model)
    # No test row is inspected until all choices for the action are final.
    tests = data["structure"].get("tests", [])
    if not isinstance(tests, list) or len(tests) > 16:
        raise ValueError("Задайте список до 16 отложенных тестов")
    result["tests"] = [
        _test(t, samples, degree, result, poles, contact, proof, models) for t in tests
    ]
    return Run(
        {"format": FORMAT, "input": data, "sympy": sp.__version__, "structure": result}, proof
    )


def summary(report):
    r = report["structure"]
    lo, witness = r["lower"], r["action"]
    print(
        r["status"],
        "число полей (+/−)",
        f"{lo['positive']}/{lo['negative']}",
        "…",
        f"{witness['positive']}/{witness['negative']}",
    )
    if r["minimal_kernel_identified"]:
        print("Ядро минимальной модели определено однозначно")
    else:
        print("Показан один пример. Единственность ядра не установлена")
    for f in witness["fields"]:
        print(
            "  ",
            "+" if f["sign"] > 0 else "−",
            "m² =",
            f["mass_squared"],
            "связь =",
            f"√({f['strength']}) × {f['axis']}",
        )
    for t in r["tests"]:
        print("z =", t["z"], "прогноз примера", t["witness"])
        if t.get("excludes_cap"):
            print("  Тест исключает все модели с числом полюсов ≤", t["pole_cap"])
    for model in r["dressing"].get("models", []):
        print("Экспоненциальный множитель на центрах данных, отношение за шаг", model["ratio"])
        for t in model["tests"]:
            print("  z =", t["z"], "прогноз", t.get("prediction", t.get("status")))
