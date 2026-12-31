"""Rational cone certificates for homogeneous polynomial inequalities."""

import json
from copy import deepcopy
from fractions import Fraction as Q
from math import comb

import sympy as sp

from . import ceiling_cones as cones
from . import lab
from .rescale import label, rat

FORMAT = "physics-cas/ceiling/1"


def check(ok, message="Проверьте данные однородной формы"):
    if not ok:
        raise ValueError(message)


def model(n):
    """Necessary cubic constraint at a putative point with n E >= D."""
    h, p, z, r = sp.symbols("H P Z slack")
    e = (h + 2 * p + 2 * z + r) / (sp.Rational(n) - 48)
    c = 21 * e + z
    q = h + p
    d = p + q + 2 * c + 6 * e
    a = q + c + e / 2
    f = d - 3 * e / 2 + (p + q) / 2
    out = (c + 7 * e - h) * (p + q + 4 * c - 6 * e) ** 2 - (a * a + f * f) * (4 * z - 2 * h + q)
    return {m: Q(v) for m, v in sp.Poly(out, h, p, z, r).terms() if v}


def parse(s):
    check(type(s) is dict and s.get("mode") in ("model", "form"))
    options = {"depth", "order", "budget"}
    limits = []
    for name, default, lo, hi in (
        ("depth", 4, 0, 8),
        ("order", 9, 1, 24),
        ("budget", 2048, 0, 30000),
    ):
        x = s.get(name, default)
        check(
            type(x) is int and lo <= x <= hi, f"Параметр {name} должен быть целым от {lo} до {hi}"
        )
        limits.append(x)
    if s["mode"] == "model":
        check(s.keys() - options == {"mode", "factor"})
        n = rat(s["factor"])
        check(48 < n <= 10000, "Параметр n должен быть больше 48 и не превосходить 10000")
        return ["H", "P", "z", "r"], model(n), 3, True, limits
    check(s.keys() - options == {"mode", "axes", "terms", "goal"})
    check(s["goal"] in ("positive", "nonnegative"))
    axes = s["axes"]
    check(type(axes) is list and 1 <= len(axes) <= 8 and len(set(map(label, axes))) == len(axes))
    n = len(axes)
    rows = s["terms"]
    check(type(rows) is list and 1 <= len(rows) <= 192)
    d = None
    out = {}
    for row in rows:
        check(type(row) is list and len(row) == n + 1)
        v = rat(row[0])
        m = tuple(row[1:])
        check(all(type(t) is int and 0 <= t <= 10 for t in m))
        d = sum(m) if d is None else d
        check(sum(m) == d and 1 <= d <= 10, "Все мономы должны иметь одинаковую степень от 1 до 10")
        out[m] = out.get(m, Q(0)) + v
    check(comb(n + d - 1, d) <= 160, "Слишком много возможных мономов")
    return axes, {m: v for m, v in out.items() if v}, d, s["goal"] == "positive", limits


def describe(axes, p, d, strict):
    return {
        "axes": axes,
        "degree": d,
        "goal": "positive" if strict else "nonnegative",
        "terms": [[str(v), *m] for m, v in sorted(p.items(), reverse=True)],
    }


def study(s):
    names, p, d, strict, limits = parse(s)
    return {
        "format": FORMAT,
        "input": deepcopy(s),
        "form": describe(names, p, d, strict),
        **cones.search(p, len(names), d, strict, *limits),
    }


def audit(z):
    from .ceiling_check import verify

    check(type(z) is dict and type(z.get("input")) is dict and z.get("format") == FORMAT)
    try:
        names, p, d, strict, limits = parse(z["input"])
        check(lab.encode(describe(names, p, d, strict)) == lab.encode(z["form"]))
        verify(z, len(names), p, d, strict, limits)
        check(lab.encode(study(z["input"])) == lab.encode(z), "Результат поиска отличается")
    except (KeyError, TypeError, AttributeError, ArithmeticError, IndexError) as exc:
        raise ValueError("Некорректный сертификат знака") from exc
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(z, extra):
    check(type(extra) is dict and extra and "mode" not in extra)
    return study(audit(z)["input"] | extra)


def summary(z):
    print("Переменные", *z["form"]["axes"], "· степень", z["form"]["degree"])
    if z["status"] == "proved":
        print(
            "Знак доказан",
            "· положительна вне нуля" if z["form"]["goal"] == "positive" else "· неотрицательна",
            "· областей",
            (z["work"]["nodes"] + 1) // 2,
        )
        if z["input"]["mode"] == "model":
            print("Для положительных минимумов ведущего потенциала V < 𝒟 /", z["input"]["factor"])
    elif z["status"] == "counterexample":
        print("Контрпример для формы", *z["point"], "· значение", z["value"])
        if z["input"]["mode"] == "model":
            print("Свидетель относится только к достаточному условию на кубическую форму")
    else:
        print("Поиск не решил задачу при указанных ограничениях")


def main(argv):
    from . import ceiling_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "ceiling",
        "Доказать знак однородной формы",
        study=study,
        replay=replay,
        audit=audit,
        observe=observe,
        summary=summary,
        proofs=ceiling_lean,
    )
