"""Pointwise tests of a trace-free symmetric square and two robust experiments."""

import json
from copy import deepcopy
from fractions import Fraction as Q
from math import sqrt

from sympy import QQ_I

from . import copy_algebra as alg
from . import copy_bounds, copy_summary, lab
from .copy_algebra import check
from .rescale import rat

FORMAT = "physics-cas/copies/1"
SCOPE = "Algebra at a point in the supplied frame. No Maxwell or Einstein evolution is inferred."


def amplitudes(data):
    check(
        {"mode", "d", "n"}
        <= data.keys()
        <= {"mode", "d", "n", "boost", "bits", "error", "absolute_sq"}
    )
    d, n = alg.scalar(data["d"]), alg.scalar(data["n"])
    b = rat(data.get("boost", 1))
    check(b > 0, "Параметр буста должен быть положительным")
    return d, QQ_I(b**2) * n


def classify(q):
    from .copy_discover import evaluate

    result = alg.classify(q)
    cubics = evaluate(q)
    check(result["single"] == all(x == ["0", "0"] for x in cubics), "Тесты разложения расходятся")
    return result | {"cubic_values": cubics}


def study(data):
    check(
        type(data) is dict
        and data.get("mode") in ("tensor", "wave", "field", "discover", "uniform", "summary"),
        "Выберите discover, tensor, wave, summary, uniform или field",
    )
    mode = data["mode"]
    base = {"format": FORMAT, "input": deepcopy(data), "scope": SCOPE}
    if mode == "discover":
        from .copy_discover import discover

        return base | discover(data)
    if mode == "summary":
        return base | copy_summary.summarize(data)
    if mode == "uniform":
        check(
            set(data) in ({"mode", "error"}, {"mode", "error_sq"}), "Используйте error или error_sq"
        )
        value = rat(data.get("error", data.get("error_sq")))
        check(value >= 0, "Допуск должен быть неотрицательным")
        q = value**2 if "error" in data else value
        return base | {
            "relative_budget_sq": str(q),
            "sharp_limit_sq": "1/2",
            "extreme": "diag(1, omega, conjugate(omega)), omega=(-1+i*sqrt(3))/2",
            "status": "always_compatible" if 2 * q >= 1 else "can_reject",
        }
    if mode == "field":
        return base | copy_bounds.field(data)
    if mode == "tensor":
        check({"mode", "electric"} <= data.keys() <= {"mode", "electric", "magnetic"})
        result = classify(alg.tensor(data))
        return base | result | {"status": "single" if result["single"] else "excluded"}
    d, n = amplitudes(data)
    result = classify(alg.wave(d, n))
    check(result["passes_scalar_test"] and result["single"] == (not d or not n))
    return (
        base
        | result
        | {"effective": [alg.pair(d), alg.pair(n)]}
        | copy_bounds.experiment(data, alg.squared(d), alg.squared(n))
    )


def audit(r):
    from .copy_check import verify

    check(type(r) is dict and r.get("format") == FORMAT)
    try:
        check(lab.encode(r) == lab.encode(study(r["input"])), "Запись разложения изменена")
        verify(r)
    except (LookupError, TypeError, ArithmeticError, AttributeError) as exc:
        raise ValueError("Повреждённая запись разложения") from exc
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(r, extra):
    data = deepcopy(audit(r)["input"])
    if data["mode"] == "discover":
        check(type(extra) is dict and extra.get("mode") in ("wave", "tensor"))
        return study(extra)
    if data["mode"] == "tensor" and type(extra) is dict and extra.get("mode") == "summary":
        return study(copy_summary.forget(r, extra))
    if data["mode"] == "summary":
        check(
            type(extra) is dict
            and extra
            and extra.keys() <= copy_summary.OPTIONS | copy_summary.READINGS
        )
        if "error" in extra:
            data.pop("error_sq", None)
        if "error_sq" in extra:
            data.pop("error", None)
        return study(data | extra)
    fields = {
        "field": {"bits", "scale", "error"},
        "uniform": {"error", "error_sq"},
        "tensor": {"electric", "magnetic"},
        "wave": {"boost", "bits", "error", "absolute_sq", "n", "d"},
    }
    check(type(extra) is dict and extra and extra.keys() <= fields[data["mode"]])
    if "error" in extra:
        data.pop("absolute_sq", None)
        data.pop("error_sq", None)
    if "absolute_sq" in extra or "error_sq" in extra:
        data.pop("error", None)
    return study(data | extra)


def summary(r):
    mode = r["input"]["mode"]
    print("Разложение в одной точке ·", mode, "·", r["status"])
    if mode == "discover":
        for row in r["search"]:
            print(
                "До степени",
                row["degree"],
                "· ранг",
                row["rank"],
                "из",
                row["monomials"],
                "· новых уравнений",
                len(row["new"]),
            )
        return
    if mode == "summary":
        return copy_summary.summary(r)
    if mode == "uniform":
        print("Квадрат относительного допуска", r["relative_budget_sq"], "· точная граница 1/2")
        if r["status"] == "can_reject":
            print("При таком допуске существуют тензоры, исключающие одно поле.")
        else:
            print(
                "При таком допуске все симметричные тензоры 3 × 3 с нулевым следом допускают одно поле."
            )
        return
    if mode == "field":
        l, u = r["intensity"]
        print(f"Точный порог для меньшего квадрата нормы лежит в [{l}, {u}]")
        return
    print("Проверка по двум следам", "пройдена" if r["passes_scalar_test"] else "не пройдена")
    if r["single"]:
        print("Точное разложение", r["witness"])
    else:
        print("Одно поле исключено при нулевой ошибке · нарушено равенство", r["failed_minor"])
    if mode == "wave":
        l, u = r["distance_sq"]
        print("Оптимальная ветвь", r["branch"])
        print(f"Квадрат расстояния лежит в [{l}, {u}]")
        if Q(r["norm_sq"]):
            size = Q(r["norm_sq"])
            print(
                "Относительное расстояние ≈",
                f"{sqrt((Q(l) + Q(u)) / (2 * size)):.9g}",
                "(по середине интервала)",
            )


def main(argv):
    from . import copies_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "copies",
        "Проверить разложение тензора и устойчивость вывода к ошибкам",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=copies_lean,
    )
