"""Falsify or construct monotone maps, with an optional quantized search."""

import json
import re
from copy import deepcopy
from fractions import Fraction as Q

from . import dilation as d
from . import flux, lab, matching
from . import flux_bounds as fb
from . import isotone_bounds as bounds
from . import isotone_search as search
from . import matching_bounds as mb
from . import matching_search as ms
from .barrier import SOURCE
from .casimir_shells import check
from .vacuum_series import Box

FORMAT = "physics-cas/isotone/1"


def number(v):
    check(
        (type(v) is int and 0 < v <= 10**48)
        or (
            isinstance(v, str)
            and 0 < len(v) <= 48
            and re.fullmatch(r"[0-9]+(?:/[1-9][0-9]*|\.[0-9]+)?", v)
        ),
        "Нужны положительные целые числа либо строки с рациональными числами",
    )
    x = Q(v)
    check(x > 0, "Относительную погрешность здесь задаём для положительных чисел")
    return x


def cell(v):
    if isinstance(v, list):
        check(len(v) == 2, "Интервал задаётся двумя числами")
        a, b = map(number, v)
        check(a <= b, "Переставлены границы интервала")
        return Box(a, b)
    a = number(v)
    return Box(a, a)


def parse(s):
    check(
        isinstance(s, dict) and s.get("mode") in ("table", "scan", "lattice"),
        "Укажите режим table, scan или lattice",
    )
    if s["mode"] == "table":
        check(
            set(s) == {"mode", "rows"}
            and isinstance(s["rows"], list)
            and 2 <= len(s["rows"]) <= 256
            and all(isinstance(row, list) and 2 <= len(row) <= 7 for row in s["rows"]),
            "Последний столбец таблицы задаёт выходную величину",
        )
        return [[cell(v) for v in row] for row in s["rows"]]
    check(s.get("energy") in ("local", "reference"), "Укажите единицы энергии")
    if s["mode"] == "scan":
        check(
            set(s) == {"mode", "energy", "ppm", "strategy", "positive"}
            and s["strategy"] in ("tight", "robust")
            and type(s["positive"]) is bool
            and type(s["ppm"]) is int
            and 1 <= s["ppm"] <= (3000 if s["strategy"] == "tight" else 12000),
            "Проверьте стратегию и окно по квадрату связи",
        )
    else:
        check(
            set(s) == {"mode", "energy", "sectors"}
            and isinstance(s["sectors"], list)
            and 2 <= len(s["sectors"]) <= 24
            and all(isinstance(pair, list) and len(pair) == 2 for pair in s["sectors"]),
            "Для каждого сектора укажите x и G",
        )
    return None


def validate(pairs):
    check(
        all(
            type(x) is int
            and 1 <= abs(x) <= ms.MAX_X
            and type(g) is int
            and 0 < g <= 100000
            and flux.image(x, 1, g)
            for x, g in pairs
        )
        and len(set(pairs)) == len(pairs),
        "Нужны разные квантованные секторы при y=1",
    )


def band(v, digits=15):
    return Box(*map(Q, fb.emit(v, digits)))


def project(row, wall0, scale0, reference):
    e = flux.energy(row)
    gauge = wall0 * d.inverse(d.monomial(row, [1] * 6 + [0]))
    scale = d.monomial(row, [1] * 7) * d.inverse(scale0)
    return (band(e * scale.power(2), 12) if reference else e, band(gauge), band(scale))


def candidate_pairs(s, submitted):
    if s["mode"] == "lattice":
        return tuple(map(tuple, s["sectors"]))
    if submitted is None:
        return search.select(s["ppm"], s["positive"], s["strategy"])
    rows = submitted.get("minima")
    check(
        isinstance(rows, list)
        and 2 <= len(rows) <= 8
        and all(
            isinstance(r, dict)
            and isinstance(r.get("flux"), list)
            and len(r["flux"]) == 3
            and r["flux"][1] == 1
            for r in rows
        ),
        "Повреждён список минимумов",
    )
    return tuple((r["flux"][0], r["flux"][2]) for r in rows)


def lattice(s, submitted):
    pairs = candidate_pairs(s, submitted)
    validate(pairs)
    if submitted is not None:
        check(
            isinstance(submitted.get("reference"), dict)
            and isinstance(submitted.get("minima"), list)
            and len(submitted["minima"]) == len(pairs)
            and all(isinstance(v, dict) for v in submitted["minima"]),
            "Проверьте центры минимумов",
        )
        zero = matching.numbers(submitted["reference"].get("center"), 10)
    else:
        zero = ms.ref_center()
    base, wall0 = mb.reference(zero)
    scale0 = d.monomial(base, [1] * 7)
    rows, table = [], []
    for i, (x, g) in enumerate(pairs):
        t = (x, 1, g)
        center = (
            search.center(x, g)
            if submitted is None
            else matching.numbers(submitted["minima"][i].get("center"), 10)
        )
        row = fb.certify(t, center)
        fiber = round(Q(-x, 12)), 0
        row.update(raw=list(flux.lift(*t, *fiber)), fiber=list(fiber))
        row["observables"] = d.quantities(row)
        data = project(row, wall0, scale0, s["energy"] == "reference")
        if s["mode"] == "scan":
            e = flux.energy(row)
            check(
                0 < e.lo <= e.hi < 100
                and (x > 0 or not s["positive"])
                and (data[1] - mb.point(Q(1))).absolute().hi < Q(s["ppm"], 10**6),
                "Минимум вне заданного окна",
            )
        rows.append(row)
        table.append(data)
    result = bounds.analyze(table)
    if s["mode"] == "scan":
        check(
            result["status"] == "excluded" and (s["strategy"] == "robust" or len(rows) == 4),
            "Выбранные интервалы не исключают все направления",
        )
    return {
        "source": SOURCE,
        "model": matching.MODEL,
        "reference": deepcopy(base),
        "minima": rows,
        "columns": ["E*(S/S0)^2" if s["energy"] == "reference" else "E", "R", "S/S0"],
    } | result


def compute(s, submitted=None):
    table = parse(s)
    result = bounds.analyze(table) if table is not None else lattice(s, submitted)
    return {"format": FORMAT, "input": deepcopy(s)} | result


def study(s):
    return compute(s)


def audit(z):
    check(isinstance(z, dict) and z.get("format") == FORMAT and "input" in z, "Неизвестный отчёт")
    r = compute(z["input"], z)
    check(lab.encode(r) == lab.encode(z), "Не подтверждены сравнения, интервалы или свидетель")
    return r


def replay(path):
    z = json.loads(path.read_text())
    audit(z)
    r = study(z["input"])
    check(lab.encode(r) == lab.encode(z), "Результат поиска изменился")
    return r


def observe(z, extra):
    check(isinstance(extra, dict) and extra and "mode" not in extra, "Нельзя менять режим")
    return study(audit(z)["input"] | extra)


def summary(r):
    print(
        {
            "excluded": "Все направления монотонности исключены.",
            "compatible": "Нашлось направление для всех допустимых данных.",
            "unresolved": "Интервалы не позволяют решить вопрос.",
        }[r["status"]]
    )
    for name, key in (("Только выход", "fixed_inputs"), ("Все столбцы", "joint")):
        print(
            name,
            "· границы порога в миллионных долях",
            "…".join(format(float(Q(t) * 10**6), ".12g") for t in r[key]),
        )
    for direction, info in r["orientations"].items():
        if "obstruction" in info:
            i, j = info["obstruction"]["pair"]
            print(direction, "· противоречие в строках", i + 1, "и", j + 1)
    if r.get("minima"):
        print("Секторы (x,G) при y=1", *(tuple(v["flux"][::2]) for v in r["minima"]))
    print("Независимые интервалы. Включение границы указано в отчёте.")


def main(argv):
    from . import isotone_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "isotone",
        "Искать монотонные функции на интервальных данных",
        study=study,
        replay=replay,
        audit=audit,
        observe=observe,
        summary=summary,
        proofs=isotone_lean,
    )
