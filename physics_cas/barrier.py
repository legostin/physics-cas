"""Reproduce and continue a local minimum and saddle at fixed flux."""

import json
import re
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache

from . import lab
from .barrier_paths import build
from .stationary import require

FORMAT = "physics-cas/barrier/1"
SOURCE = "17e778f1a80e3e3f0ec495c77283360f00e2feb4"


def number(value):
    require(
        type(value) in (int, str)
        and len(str(value)) <= 80
        and re.fullmatch(r"[+-]?(?:[0-9]+(?:/[0-9]+|\.[0-9]+)?)", str(value)),
        "Укажите целое число или строку с десятичной или обычной дробью",
    )
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("Проверьте дробь") from exc


def integer(value, lo, hi):
    require(type(value) is int and lo <= value <= hi, f"Нужно целое от {lo} до {hi}")


def parameters(s):
    keys = {
        "local": {"bulk", "wall", "nodes"},
        "fold": {"share", "samples"},
        "profile": {"share"},
        "map": {"divisions", "samples"},
    }
    require(
        isinstance(s, dict)
        and isinstance(s.get("mode"), str)
        and s["mode"] in keys
        and set(s) == keys[s["mode"]] | {"mode", "order"},
        "Проверьте поля задачи barrier",
    )
    require(
        type(s["order"]) is int and s["order"] in (48, 64, 80),
        "Допустимы 48, 64 или 80 узлов на часть интеграла",
    )
    if "share" in s:
        require(0 <= number(s["share"]) <= 1, "Доля стенки должна быть от 0 до 1")
    if "samples" in s:
        integer(s["samples"], 4, 64)
    if s["mode"] == "map":
        integer(s["divisions"], 4, 64)
    if s["mode"] == "local":
        integer(s["nodes"], 3, 8)
        require(
            abs(number(s["bulk"])) <= 10**30 and abs(number(s["wall"])) <= 1000,
            "Для больших поправок используйте продолжение ветви fold",
        )
    return s["mode"]


@lru_cache(maxsize=40)
def calculate(key):
    s = json.loads(key)
    mode = parameters(s)
    branch = build(s["order"])
    if mode == "local":
        result = branch.local(float(number(s["bulk"])), float(number(s["wall"])), s["nodes"])
    elif mode == "map":
        result = branch.survey(s["divisions"], s["samples"])
    elif mode == "profile":
        result = branch.fixed_shape_path(float(number(s["share"])))
    else:
        result = branch.trace(float(number(s["share"])), s["samples"])
    return {
        "format": FORMAT,
        "input": s,
        "model": "2612.30255 section 5.6",
        "source": SOURCE,
        "scope": "fixed-flux static mean potential",
        "reference": branch.reference(),
        **result,
    }


def study(s):
    parameters(s)
    return deepcopy(calculate(lab.encode(s)))


def audit(z):
    require(
        isinstance(z, dict) and z.get("format") == FORMAT and "input" in z,
        "Неизвестный отчёт barrier",
    )
    r = study(z["input"])
    require(lab.encode(z) == lab.encode(r), "Расчёт barrier расходится с отчётом")
    return r


def observe(z, extra):
    require(
        isinstance(extra, dict) and extra and "mode" not in extra,
        "Укажите изменяемые параметры в том же режиме",
    )
    return study(audit(z)["input"] | extra)


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    ref = r["reference"]
    print("Базовый барьер / энергия минимума", ref["relative"])
    print("Объём седла / объём минимума", ref["saddle"]["volume"])
    if r["status"] == "pair":
        result = r["response"]
        print("Изменение высоты относительно исходной", result["total"])
        print("Вклад сверх суммы отдельных изменений", result["mixed"])
        print("Статический расчёт при фиксированном потоке")
    else:
        print("Отдельные пороги коэффициентов", *r["axes"])
        if "candidate" in r:
            row = r["candidate"]
            print("Кандидат на минимальную сумму долей", row["threshold"])
            print("Доля стенки в смеси", row["share"])
        elif "fold" in r:
            print("Сумма долей при слиянии", r["fold"]["threshold"])
            print("Объём при слиянии / исходный объём", r["fold"]["volume"])
        else:
            print("Порог на фиксированном пути", r["threshold"])
        print("Формальная экстраполяция двух поправок за пределы малых коэффициентов")


def main(argv):
    from . import barrier_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "barrier",
        "Проследить высоту барьера в модели M-теории",
        study=study,
        replay=replay,
        audit=audit,
        summary=summary,
        observe=observe,
        proofs=barrier_lean,
    )
