"""Exact projection, inversion and local energy bounds for two classes of fluxes."""

import json
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache
from itertools import pairwise

from . import flux_bounds as bounds
from . import lab
from .barrier import SOURCE
from .casimir_shells import check
from .vacuum_series import Box

FORMAT = "physics-cas/flux/1"


def available(p):
    a, b, u, v, g = p
    return a % 4 == 0 and all((t - a) % 8 == 0 for t in (b, u, v)) and (g + a - 4) % 8 == 0


def image(x, y, z):
    return (x - y) % 2 == 0 and (z - 2 * x * y + 4) % 8 == 0


def project(p):
    check(available(p), "Пятёрка вне двух классов с шагами 8")
    a, b, u, v, g = p
    return (6 * a + 5 * u) // 4, (6 * b + 5 * v) // 4, g - u * v // 8


def lift(x, y, z, i=0, j=0):
    check(image(x, y, z), "Нет такого прообраза в двух классах")
    return (
        4 * x + 40 * i,
        4 * y + 40 * j,
        -4 * x - 48 * i,
        -4 * y - 48 * j,
        z + 2 * (x + 12 * i) * (y + 12 * j),
    )


def coordinates(p):
    x, y, z = project(p)
    i, j = (p[0] - 4 * x) // 40, (p[1] - 4 * y) // 40
    check(lift(x, y, z, i, j) == tuple(p))
    return {"status": "lifted", "raw": list(p), "flux": [x, y, z], "fiber": [i, j]}


def energy(row):
    return Box(*map(Q, row["energy"]))


def window(lo, hi):
    """Representatives up to simultaneous sign reversal for |x|,|y| ≤ 1, xy ≠ 0."""
    return [(1 if z % 8 == 6 else -1, 1, z) for z in range(lo, hi + 1) if z % 4 == 2]


def parameters(s):
    kinds = {
        "project": {"raw"},
        "lift": {"flux", "fiber"},
        "window": {"low", "high"},
        "sign": {"effective"},
    }
    check(
        isinstance(s, dict)
        and isinstance(s.get("mode"), str)
        and s["mode"] in kinds
        and set(s) == kinds[s["mode"]] | {"mode"},
        "Проверьте поля задачи flux",
    )
    for key, length in (("raw", 5), ("flux", 3), ("fiber", 2)):
        if key in s:
            row = s[key]
            check(
                isinstance(row, list)
                and len(row) == length
                and all(type(x) is int and abs(x) <= 10**12 for x in row),
                "Нужен список целых чисел заданной длины",
            )
    for k in ("effective", "low", "high"):
        if k in s:
            check(
                type(s[k]) is int and 79750 <= s[k] <= 79980,
                "Локальный поиск минимума настроен на 79750 ≤ G ≤ 79980",
            )
    if s["mode"] == "window":
        check(s["low"] <= s["high"] <= s["low"] + 120, "Укажите окно шириной до 120")
    if s["mode"] == "sign":
        check(s["effective"] % 4 == 2, "Для сравнения нужно G = 2 mod 4")
    return s["mode"]


@lru_cache(maxsize=72)
def locate(t):
    return bounds.locate(t)


def at(t, rows):
    if rows is None:
        center = locate(t)
    else:
        row = rows.get(t)
        check(
            isinstance(row, list)
            and len(row) == 10
            and all(
                isinstance(r, str) and 0 < len(r) <= 72 and all(v in "-0123456789/" for v in r)
                for r in row
            ),
            "Нужны точные координаты центра",
        )
        center = tuple(map(Q, row))
    out = bounds.certify(t, center)
    out["raw"] = list(lift(*t)) if image(*t) else None
    return out


def compute(s, centers=None):
    mode = parameters(s)
    result = {
        "format": FORMAT,
        "input": deepcopy(s),
        "source": SOURCE,
        "scope": "two exhibited classes, p3'=20/3, c0=-8, j=1",
        "model": "2612.30255 (4.15), reference mean potential",
    }
    if mode == "project":
        p = s["raw"]
        return result | (coordinates(p) if available(p) else {"status": "outside"})
    if mode == "lift":
        t = s["flux"]
        return result | (coordinates(lift(*t, *s["fiber"])) if image(*t) else {"status": "outside"})
    if mode == "sign":
        z = s["effective"]
        rows = [at((x, 1, z), centers) for x in (-1, 1)]
        delta = energy(rows[1]) - energy(rows[0])
        return result | {
            "status": "control",
            "rows": rows,
            "same_minus_opposite": delta.record(),
            "allowed": next(i for i, r in enumerate(rows) if r["raw"] is not None),
        }
    lo, hi = s["low"], s["high"]
    rows = [at(t, centers) for t in window(lo, hi)]
    gaps = [(energy(b) - energy(a)).record() for a, b in pairwise(rows)]
    zero = [i for i in range(lo, hi + 1) if image(0, 0, i)]
    status = "empty" if not rows else "isolated"
    return result | {
        "status": status,
        "rows": rows,
        "gaps": gaps,
        "zero_runaway": zero,
        "fields": "local, 10 detuning/log/shear coordinates and b",
        "units": "10^-36 M4^4",
    }


def study(s):
    return compute(s)


def audit(z):
    """Validate the submitted centres directly. The locator need not run."""
    check(
        isinstance(z, dict) and z.get("format") == FORMAT and "input" in z, "Неизвестный отчёт flux"
    )
    rows = z.get("rows", [])
    check(isinstance(rows, list) and len(rows) <= 31)
    points = {}
    for row in rows:
        check(
            isinstance(row, dict)
            and isinstance(row.get("flux"), list)
            and len(row["flux"]) == 3
            and all(type(x) is int for x in row["flux"])
        )
        points[tuple(row["flux"])] = row.get("center")
    check(len(points) == len(rows))
    result = compute(z["input"], points)
    check(lab.encode(result) == lab.encode(z), "Данные не подтверждены")
    return result


def replay(path):
    z = json.loads(path.read_text())
    audit(z)
    result = study(z["input"])
    check(lab.encode(result) == lab.encode(z), "Поиск выбрал другой центр")
    return result


def observe(z, extra):
    check(isinstance(extra, dict) and extra and "mode" not in extra)
    return study(audit(z)["input"] | extra)


def summary(r):
    if r["status"] == "lifted":
        print("Периоды", *r["raw"])
        print("Эффективные x, y, G", *r["flux"])
        print("Свободные целые i, j", *r["fiber"])
    elif r["status"] == "outside":
        print("Вне двух классов из приложения при фиксированном p′₃")
    else:
        for row in r["rows"]:
            label = "Допустимо" if row["raw"] is not None else "Только контроль"
            a, b = map(Q, row["energy"])
            print(label, *row["flux"], "E ≈", format(float((a + b) / 2), ".12g"), "× 10⁻³⁶ M₄⁴")
        if r.get("zero_runaway"):
            print("При x = y = 0 стационарной точки нет для G", *r["zero_runaway"])
        if r["status"] == "empty":
            print("В окне нет секторов с |x| = |y| = 1")
        if "same_minus_opposite" in r:
            print("Разность при одном G", *r["same_minus_opposite"])
        print("Исходный потенциал средних полей без дополнительных поправок")


def main(argv):
    from . import flux_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "flux",
        "Проверить доступность потока и локальный минимум",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=flux_lean,
    )
