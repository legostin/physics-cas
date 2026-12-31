"""Bound a positive linear ratio with one or two strict homogeneous tests."""

import json
from copy import deepcopy
from fractions import Fraction as Q

from . import lab
from .ceiling import check
from .ratio_cones import search
from .ratio_problem import parse

FORMAT = "physics-cas/ratio/1"


def cut(p, n):
    out = search(p.pull(n), p.size, p.degree, p.depth, p.order, p.budget)
    out["factor"] = str(n)
    if out["status"] == "witness":
        out.update(p.witness(n, out["point"]))
    elif out["status"] == "proved":
        path = p.path(n, out["tree"])
        if path:
            out["path"] = path
    return out


def solve(p):
    lo, hi = 0, p.steps
    route = []
    lower = upper = None

    def test(i):
        nonlocal lower, upper
        n = p.start + i * p.step
        result = cut(p, n)
        status = result["status"]
        route.append({"index": i, "factor": str(n), "status": status, "work": result["work"]})
        if status == "proved":
            lower = result
            if "path" in result:
                return "sharp"
        elif status == "witness":
            upper = result
        return status

    state = test(lo)
    if state == "proved" and hi > lo:
        state = test(hi)
        if state == "witness":
            while hi - lo > 1:
                mid = (lo + hi) // 2
                state = test(mid)
                if state == "witness":
                    hi = mid
                elif state == "proved":
                    lo = mid
                else:
                    break
            if hi - lo == 1:
                state = "bracket"
    if state == "proved":
        state = "lower_bound"
    if state == "witness":
        state = "upper_bound"
    return {"status": state, "trace": route, "lower": lower, "upper": upper}


def study(s):
    p = parse(s)
    return {
        "format": FORMAT,
        "input": deepcopy(s),
        "axes": list(p.axes),
        "degree": p.degree,
        **solve(p),
    }


def audit(r):
    from .ratio_check import verify

    check(type(r) is dict and r.get("format") == FORMAT and type(r.get("input")) is dict)
    try:
        p = parse(r["input"])
        verify(r, p)
        check(lab.encode(study(r["input"])) == lab.encode(r), "Изменена последовательность поиска")
    except (KeyError, TypeError, IndexError, AttributeError, ArithmeticError) as e:
        raise ValueError("Повреждён сертификат отношения") from e
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(z, extra):
    check(type(extra) is dict and extra and "mode" not in extra)
    return study(audit(z)["input"] | extra)


def summary(r):
    print("Проверено коэффициентов", len(r["trace"]))
    lo, hi = r["lower"], r["upper"]
    if lo:
        print("Строгая нижняя граница", lo["factor"])
        if r["input"]["mode"] == "model":
            print("В положительном минимуме", lo["factor"], "× V < 𝒟")
    if r["status"] == "sharp":
        print("Точная нижняя грань для заданных неравенств", lo["factor"])
    elif hi:
        print("Верхняя граница инфимума по неравенствам", hi["ratio"])
        if r["status"] == "bracket":
            print("Ширина интервала", Q(hi["ratio"]) - Q(lo["factor"]))
    if r["status"] == "unresolved":
        print("Не удалось завершить поиск при заданных ограничениях")
    if r["input"]["mode"] == "model":
        print("Свидетели для двух неравенств могут не соответствовать физическим минимумам")


def main(argv):
    from . import ratio_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "ratio",
        "Ограничить отношение двух величин",
        study=study,
        replay=replay,
        audit=audit,
        observe=observe,
        summary=summary,
        proofs=ratio_lean,
    )
