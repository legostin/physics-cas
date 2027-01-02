"""Repeated Einstein–Maxwell waves and a maximin sensor on a common clock."""

import json
from copy import deepcopy
from fractions import Fraction as Q
from math import isqrt

import sympy as sp

from . import lab
from .rescale import rat
from .rosen_plan import place

FORMAT = "physics-cas/rosen/1"
X = sp.Symbol("x")


def check(test, msg="Проверьте параметры волн или измерения"):
    if not test:
        raise ValueError(msg)


def coefficients(f):
    return tuple(Q(x) for x in reversed(sp.Poly(f, X, domain=sp.QQ).all_coeffs()))


def strings(r):
    return [str(t) for t in r]


def number(x, lo, hi):
    check(type(x) is int and lo <= x <= hi, f"Ожидалось целое число от {lo} до {hi}")
    return x


def settings(s):
    interval = s.get("range", [0, 1])
    check(type(interval) is list and len(interval) == 2)
    a, b = map(rat, interval)
    eps = rat(s.get("precision", "1/10000"))
    e = rat(s.get("error", 0))
    check(0 <= a < b <= 1 and 0 < eps and 0 <= e)
    return a, b, eps, number(s.get("budget", 64), 0, 128), e


def primitive(row):
    """Solve strain = mean + (1-2x)r + 2x(1-x)r' from highest degree down."""
    r = [Q(0)] * len(row)
    for j in range(len(row) - 1, 0, -1):
        r[j - 1] = ((2 * j + 1) * r[j] - row[j]) / (2 * j)
    return row[0] - r[0], r[:-1]


def wave(k, A):
    p = A * X**k
    d = sp.diff(p, X)
    h = 4 * X * (1 - X) * d**2
    c = Q(2 * k - 1, 2 * k)
    top = Q(h.subs(X, c))
    q = sp.exquo(sp.Poly(top - h, X, domain=sp.QQ), sp.Poly((X - c) ** 2, X, domain=sp.QQ))
    mean, r = primitive(coefficients(h))
    limit = isqrt(top.denominator // top.numerator)
    return {
        "profile": strings(coefficients(p)),
        "derivative": strings(coefficients(d)),
        "strain": strings(coefficients(h)),
        "argmax": str(c),
        "maximum": str(top),
        "factor": strings(coefficients(q.as_expr())),
        "mean": str(mean),
        "primitive": strings(r),
        "count": limit,
        "at_zero": limit**2 * top == 1,
        "first_impossible": str(1 - (limit + 1) ** 2 * top),
    }


def sensor_rows(k, A, orders):
    """sin²((j+1)s)+sin²((j-1)s) = 2x + 2(1-2x)sin²(js)."""
    x = sp.Poly(X, X, domain=sp.QQ)
    last = sp.Poly(0, X, domain=sp.QQ)
    current = x
    rows = []
    for n in range(1, max(orders) + 1):
        if n in orders:
            scaled = 4 * k * k * A * A * n * n
            y = 1 - (current ** (2 * k - 1)) * (1 - current) * scaled
            rows.append(coefficients(y.as_expr()))
        last, current = current, 2 * x + 2 * current - 4 * x * current - last
    return rows


def parse(s):
    check(type(s) is dict and s.get("mode") in ("slab", "sensor"))
    common = {"mode", "range", "budget", "precision", "error"}
    if s["mode"] == "sensor":
        check(set(s) <= common | {"curves"})
        items = s.get("curves")
        check(type(items) is list and 2 <= len(items) <= 8)
        rows = []
        for entry in items:
            check(type(entry) is list and 1 <= len(entry) <= 25)
            row = tuple(map(rat, entry))
            check(len(row) == 1 or row[-1] != 0, "Уберите лишние нули старших степеней")
            rows.append(row)
        return {}, [], rows, settings(s)
    check(set(s) <= common | {"degree", "amplitude", "orders"})
    k = number(s.get("degree"), 1, 12)
    A = rat(s.get("amplitude"))
    check(A > 0, "Амплитуда должна быть положительной")
    model = wave(k, A)
    orders = s.get("orders")
    if "orders" not in s:
        check(not (common - {"mode"}) & set(s), "Для поиска позиции задайте orders")
        return model, [], [], None
    check(type(orders) is list and 2 <= len(orders) <= 8)
    check(all(number(n, 1, model["count"]) for n in orders))
    check(orders == sorted(set(orders)), "Нужны различные допустимые частоты по возрастанию")
    check(
        2 * k * orders[-1] <= 24,
        "Степень полинома датчика выше 24. Порог можно получить без orders",
    )
    return model, orders, sensor_rows(k, A, orders), settings(s)


def study(s):
    model, orders, rows, opts = parse(s)
    count = model.get("count")
    result = {
        "format": FORMAT,
        "input": deepcopy(s),
        "model": model,
        "orders": orders.copy(),
        "curves": [strings(r) for r in rows],
        "sensor": place(rows, opts) if rows else None,
    }
    if len(rows) == 3:
        from .rosen_crossing import isolate

        result["sensor"]["crossing"] = isolate(rows, result["sensor"])
    if orders:
        result["signals"] = [
            {
                "n": n,
                "mean": str(1 - n * n * Q(model["mean"])),
                "minimum": str(1 - n * n * Q(model["maximum"])),
            }
            for n in orders
        ]
    result["status"] = (
        result["sensor"]["status"]
        if count is None
        else "aliased"
        if count >= 2
        else "unique"
        if count
        else "empty"
    )
    return result


def audit(r):
    from .rosen_check import verify

    check(type(r) is dict and r.get("format") == FORMAT and type(r.get("input")) is dict)
    try:
        check(lab.encode(r) == lab.encode(study(r["input"])), "Изменён отчёт о волнах")
        verify(r)
    except (KeyError, TypeError, IndexError, ArithmeticError, AttributeError) as e:
        raise ValueError("Повреждён отчёт о волнах") from e
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(r, extra):
    check(type(extra) is dict and extra and "mode" not in extra)
    return study(audit(r)["input"] | extra)


def summary(r):
    m = r["model"]
    if m:
        print("Допустимых частот", m["count"])
        if m["count"] > 1:
            print("Одинаковый перенос нейтральных частиц на границах слоя")
            print(f"Среднее Rₛₛ/2 = 1 − ({m['mean']}) n²")
        if m["at_zero"]:
            print("При предельной частоте поле меняет знак")
    if s := r["sensor"]:
        print("Положение x", s["x"])
        print("Диапазон оптимального зазора", s["lower"], s["upper"])
        print("При заданной погрешности", s["status"])


def main(argv):
    from . import rosen_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "rosen",
        "Найти неразличимые волны и выбрать положение датчика",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=rosen_lean,
    )
