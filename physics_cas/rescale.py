"""Look for exact or minimally broken scaling laws with no exponent grid."""

import json
import re
from copy import deepcopy
from fractions import Fraction as Q

from . import lab
from . import rescale_fit as fit
from . import rescale_robust as robust
from .casimir_shells import check
from .rescale_model import compile_model
from .rescale_trial import trial

FORMAT = "physics-cas/rescale/1"


def label(name):
    check(
        type(name) is str and re.fullmatch("[A-Za-z][A-Za-z0-9_]{0,39}", name),
        "Нужна короткая метка латинскими буквами, цифрами и подчёркиваниями",
    )
    return name


def rat(x):
    check(
        (type(x) is int and abs(x) <= 10**40)
        or (
            isinstance(x, str)
            and len(x) <= 48
            and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*|\.[0-9]+)?", x)
        ),
        "Нужны целые числа или строки с рациональными числами",
    )
    return Q(x)


def parse(s):
    check(isinstance(s, dict) and s.get("mode") in ("model", "fit"), "Укажите режим fit или model")
    v = compile_model(s) if s["mode"] == "model" else s
    check(set(v) == {"mode", "axes", "equations", "readings"})
    names = v["axes"]
    check(
        isinstance(names, list)
        and 1 <= len(names) <= 12
        and len(set(map(label, names))) == len(names),
        "Нужны от одной до двенадцати разных осей",
    )
    data = v["equations"]
    check(isinstance(data, list) and 1 <= len(data) <= 32, "Нужно от 1 до 32 уравнений")
    rows = []
    for r in data:
        check(
            isinstance(r, list)
            and len(r) == len(names) + 3
            and type(r[1]) is int
            and 0 <= r[1] <= 10**40,
            "Укажите метку, целую цену, правую часть и коэффициенты",
        )
        rows.append(fit.Equation(label(r[0]), tuple(map(rat, r[3:])), rat(r[2]), r[1]))
    check(
        len({r.name for r in rows}) == len(rows) and sum(r.price > 0 for r in rows) <= 16,
        "Нужны разные имена уравнений и не более 16 платных исключений",
    )
    data = v["readings"]
    check(isinstance(data, list) and len(data) <= 32, "Слишком много наблюдаемых")
    readings = {}
    for r in data:
        check(
            isinstance(r, list) and len(r) == len(names) + 1 and label(r[0]) not in readings,
            "Укажите разные метки и по одному весу на каждую ось",
        )
        readings[r[0]] = tuple(map(rat, r[1:]))
    return v, names, rows, readings


def study(s):
    if isinstance(s, dict) and s.get("mode") == "trial":
        return {"format": FORMAT, "input": deepcopy(s)} | trial(s)
    v, names, rows, readings = parse(s)
    result = fit.search(names, rows, readings)
    return {
        "format": FORMAT,
        "input": deepcopy(s),
        "program": deepcopy(v),
        "result": result,
        "stability": robust.measure(names, rows, readings, result),
        "status": result["status"],
    }


def audit(z):
    if (
        isinstance(z, dict)
        and isinstance(z.get("input"), dict)
        and z["input"].get("mode") == "trial"
    ):
        check(isinstance(z.get("row"), dict))
        out = {"format": FORMAT, "input": deepcopy(z["input"])} | trial(z["input"], z["row"])
        check(lab.encode(z) == lab.encode(out), "Пробная точка не подтверждена")
        return out
    check(
        type(z) is dict
        and set(z) == {"format", "input", "program", "result", "stability", "status"}
        and z["format"] == FORMAT
        and type(z["result"]) is dict
        and z["status"] == z["result"].get("status"),
        "Неверный формат отчёта",
    )
    try:
        v, names, rows, readings = parse(z["input"])
        check(lab.encode(z["program"]) == lab.encode(v), "Уравнения отличаются от входных")
        fit.verify(names, rows, readings, z["result"])
        robust.verify(names, rows, readings, z["result"], z["stability"])
    except (KeyError, TypeError, IndexError, AttributeError, ArithmeticError) as error:
        raise ValueError("Некорректные данные масштабирования") from error
    return z


def replay(path):
    z = json.loads(path.read_text())
    audit(z)
    result = study(z["input"])
    check(lab.encode(result) == lab.encode(z), "Изменился результат поиска")
    return result


def observe(z, extra):
    check(isinstance(extra, dict) and extra and "mode" not in extra)
    return study(audit(z)["input"] | extra)


def summary(r):
    if r["input"]["mode"] == "trial":
        print("Из сектора", *r["row"]["flux"], "в", *r["destination"]["flux"])
        for key, v in (("Минимум", r["row"]["energy"]), ("Пробная энергия", r["energy"])):
            print(key, "≈", format(float(Q(v[0])), ".11g"), "× 10⁻³⁶ M₄⁴")
        print("Устойчивость в конечной точке не предполагается")
        return
    result = r["result"]
    if result["cost"] is None:
        print("Обязательные уравнения противоречат друг другу")
        return
    print("Минимальная цена исключений", result["cost"])
    if "radius" in r["stability"]:
        print("Порог относительного изменения цен", r["stability"]["radius"])
    print("Оси", *r["program"]["axes"])
    for fam in result["families"]:
        print("Частное решение", *fam["point"])
        print("Свободные параметры", *fam["free"] or ["нет"])
        for name, offset in fam["offsets"].items():
            print(name, "отклонение степени", offset)
        for name, reading in fam["readings"].items():
            print(
                name,
                reading["at"] if not any(map(Q, reading["slopes"])) else "зависит от параметров",
            )
    if r["input"]["mode"] == "model":
        print("Показатели для ведущих членов. Изменение минимума требует отдельной проверки.")


def main(argv):
    from . import rescale_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "rescale",
        "Искать масштабирование и его нарушения",
        study=study,
        replay=replay,
        audit=audit,
        observe=observe,
        summary=summary,
        proofs=rescale_lean,
    )
