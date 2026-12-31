"""Optimise one rational observable as a function of a second observable."""

import json
from copy import deepcopy
from fractions import Fraction as Q

from . import lab, tradeoff_margin
from .ceiling import check
from .ceiling_cones import search, value
from .tradeoff_problem import derivative_test, directions, parse, rows

FORMAT = "physics-cas/tradeoff/1"


def order_test(p, section):
    f = derivative_test(section, p.degree)
    out = {"form": rows(f)}
    if not f:
        return out | {"status": "constant"}
    for side, k in (("nonincreasing", 1), ("nondecreasing", -1)):
        t = search({m: k * v for m, v in f.items()}, 4, 2 * p.degree - 2, False, *p.limits)
        out[side] = t
        if t["status"] == "proved":
            return out | {"status": side}
    # An unresolved sign alone is insufficient to infer nonmonotonicity.
    # Look for two explicit steps with opposite strict changes of the ratio.
    examples = {}
    for den in (4, 16, 64):
        previous = None
        for i in range(den + 1):
            pt = [den - i, i]
            v = Q(value(section[0], pt), value(section[1], pt))
            if previous is not None and previous != v:
                examples.setdefault("rise" if v > previous else "fall", [den - i + 1, i - 1, *pt])
            previous = v
        if len(examples) == 2:
            return out | {"status": "nonmonotone", "examples": examples}
    return out | {"status": "uncertified"}


def solve(p):
    den = search(p.pair[1], p.n, p.degree, True, *p.limits)
    route = []
    reply = {"denominator": den, "trace": route, "winner": None}
    if den["status"] != "proved":
        return reply | {
            "status": "nonpositive" if den["status"] == "counterexample" else "unresolved"
        }
    uncertain = False
    for ray in directions(p.n - 1, p.order):
        section = p.section(ray)
        diff, degree = p.compare(section)
        result = search(diff, p.n, degree, False, *p.limits)
        route.append({"weights": list(ray), "degree": degree, "result": result})
        if result["status"] == "unresolved":
            uncertain = True
        if result["status"] == "proved":
            return reply | {
                "winner": {
                    "weights": list(ray),
                    "coefficients": list(map(str, p.coeff(ray))),
                    "section": [rows(f) for f in section],
                    "curve": p.curve(section),
                    "difference": rows(diff),
                    "monotonicity": order_test(p, section),
                },
                "status": "optimal",
            }
    return reply | {"status": "unresolved" if uncertain else "excluded"}


def study(s):
    p = parse(s)
    out = {
        "format": FORMAT,
        "input": deepcopy(s),
        "axes": list(p.axes),
        "direction": p.direction,
        "degree": p.degree,
        "weights": list(map(str, p.weights)),
        **solve(p),
    }
    if s["mode"] == "model":
        out["penalty"] = tradeoff_margin.search()
    return out


def audit(r):
    from .tradeoff_check import verify

    check(type(r) is dict and r.get("format") == FORMAT and type(r.get("input")) is dict)
    try:
        p = parse(r["input"])
        verify(r, p)
        check(lab.encode(r) == lab.encode(study(r["input"])), "Изменён отчёт условной оптимизации")
    except (KeyError, TypeError, IndexError, ArithmeticError, AttributeError) as e:
        raise ValueError("Повреждён отчёт условной оптимизации") from e
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(r, extra):
    check(type(extra) is dict and extra and "mode" not in extra)
    return study(audit(r)["input"] | extra)


def formula(row):
    return (
        " + ".join(
            f"{c}" + (f"*r^{i}" if i >= 2 else "*r" if i else "")
            for i, c in enumerate(row)
            if c != "0"
        )
        or "0"
    ).replace("+ -", "- ")


def summary(r):
    win = r["winner"]
    if win:
        n, d = win["curve"]
        print(
            "Условный максимум" if r["direction"] == "max" else "Условный минимум",
            f"({formula(n)}) / ({formula(d)})",
        )
        print("Доли свободной суммы", win["weights"])
        print("Монотонность", win["monotonicity"]["status"])
        if r["input"]["mode"] == "model":
            print(
                "Для физического минимума получена строгая оценка сверху на 16/s − 1 при r = V/𝒟."
            )
            print("Коэффициент у границы", r["penalty"]["accepted"]["coefficient"])
            print("12 + 143 r < s < 16")
    elif r["status"] == "excluded":
        print("Точные контрпримеры для всех рассмотренных постоянных долей")
    elif r["status"] == "nonpositive":
        print("Знаменатель неположителен в ненулевой точке", r["denominator"]["point"])
    else:
        print("Недостаточно данных для вывода при заданных ограничениях")


def main(argv):
    from . import spectral_cli, tradeoff_lean

    return spectral_cli.main(
        argv,
        "tradeoff",
        "Оптимизировать отношение при фиксированной доле",
        study=study,
        replay=replay,
        audit=audit,
        observe=observe,
        summary=summary,
        proofs=tradeoff_lean,
    )
