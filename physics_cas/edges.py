"""Calibrate optical edge profiles and bound inverse tests from interval data."""

import json
from copy import deepcopy
from fractions import Fraction as Q
from math import ceil, floor

from . import lab
from .rescale import rat

FORMAT = "physics-cas/edges/1"
LOW = Q(1454911, 23040000)
HIGH = Q(3211, 27648)
AXES = ("p", "q", "r")


def check(ok, message="Проверьте данные пороговой задачи"):
    if not ok:
        raise ValueError(message)


def parse(s):
    check(type(s) is dict and s.get("mode") in ("wave", "moments", "enclose"))
    n = rat(s["rate"]) if "rate" in s else None
    if s["mode"] == "wave":
        check(s.keys() <= {"mode", "epsilon", "rate", "max_mu"} and "epsilon" in s)
        check(n is None or n == 1 or n >= 2, "Допустимы n=1 и вещественные n≥2")
        e = rat(s["epsilon"])
        d = rat(s.get("max_mu", "1/16"))
        check(0 < e <= 1 and d > 0, "Нужны 0<ε≤1 и положительный предел настройки")
        return e, d, n
    if s["mode"] == "enclose":
        check(s.keys() <= {"mode", "epsilon", "bits", "rate"} and "epsilon" in s)
        check(n is None or n >= 2)
        e = rat(s["epsilon"])
        bits = s.get("bits", 14)
        check(0 < e <= 1 and type(bits) is int and 6 <= bits <= 18)
        return e, bits, n
    check(s.keys() <= {"mode", "rate", "strict", *AXES} and set(AXES) <= s.keys())
    check(n is None or n >= 2, "Нужен масштаб от 2")
    strict = s.get("strict", False)
    check(type(strict) is bool)
    b = []
    for name in AXES:
        v = s[name]
        check(type(v) is list and len(v) == 2)
        l, u = map(rat, v)
        check(l <= u and (name != "r" or l > 0), "Нужны упорядоченные интервалы и положительный r")
        b.append((l, u))
    return tuple(b), strict, n


def wave(e, d, n):
    # Every match lies in this interval. Every point beyond both upper
    # conditions has an actual smooth realization, unique in its tuning.
    start = max(3, ceil(1 + LOW / d))
    stop = max(3, ceil(1 + HIGH / d))
    if n is None:
        n = Q(stop)
    top = 1 + 7 * (16 + e * e) / 60
    budget = min(d, Q(1, 16))
    lower = 1 + LOW / budget
    reason = "gap"
    state = "unresolved"
    if n == 1 or n < lower:
        state = "excluded"
        reason = "unit" if n == 1 else "reality" if n < 1 + 16 * LOW else "cap"
    elif n > top and (n - 1) * d >= HIGH:
        state = "certified"
        reason = "smooth"
    return {
        "status": state,
        "reason": reason,
        "epsilon": str(e),
        "rate": str(n),
        "max_mu": str(d),
        "first_integer_bounds": [start, stop],
        "necessary_rate": str(lower),
        "sufficient_above": str(top),
        "sufficient_cap_rate": str(1 + HIGH / d),
        "mu_if_matched": [str(LOW / (n - 1)), str(min(HIGH / (n - 1), d, Q(1, 16)))]
        if state != "excluded"
        else None,
        "scope": "Signed optical profile, positive radius and a tuning cap. Exclusion rules out real matches. Certification gives a smooth pair. Integer bounds are inclusive.",
    }


def integer(offset, strict):
    return max(2, floor(offset) + 1 if strict else ceil(offset))


def cutoffs(b, strict):
    (p, P), (q, Q1), (r, R) = b
    easy = 2 + 2 * (p - Q1) / R
    hard = 2 + 2 * (P - q) / r
    return {
        "possible_cut": str(easy),
        "guaranteed_cut": str(hard),
        "first_possible": integer(easy, strict),
        "first_guaranteed": integer(hard, strict),
    }


def halves(b):
    for i, (l, u) in enumerate(b):
        if l < u:
            mid = (l + u) / 2
            yield AXES[i], mid, [b[:i] + (a,) + b[i + 1 :] for a in ((l, mid), (mid, u))]


def refine(b, strict):
    base = cutoffs(b, strict)
    if base["first_possible"] == base["first_guaranteed"]:
        return [], None
    options = []
    for axis, t, boxes in halves(b):
        outcomes = [cutoffs(z, strict) for z in boxes]
        widths = [row["first_guaranteed"] - row["first_possible"] for row in outcomes]
        options.append(
            {
                "axis": axis,
                "midpoint": str(t),
                "outcomes": outcomes,
                "worst": max(widths),
                "sum": sum(widths),
            }
        )
    best = min(options, key=lambda r: (r["worst"], r["sum"], r["axis"]))
    return options, best["axis"] if best["worst"] < base["first_guaranteed"] - base[
        "first_possible"
    ] else None


def moments(b, strict, n):
    t = cutoffs(b, strict)
    if n is None:
        n = Q(t["first_guaranteed"])
    options, best = refine(b, strict)

    def passes(key):
        v = Q(t[key])
        return n > v if strict else n >= v

    state = (
        "guaranteed"
        if passes("guaranteed_cut")
        else "possible"
        if passes("possible_cut")
        else "excluded"
    )
    return {
        "status": state,
        "rate": str(n),
        "strict": strict,
        "box": [[str(x), str(y)] for x, y in b],
        **t,
        "halvings": options,
        "recommended": best,
        "scope": "Independent closed intervals. At n≥2 compare 2(p-q) with (n-2)r. A strict test excludes equality. Proposed bisections minimize the worst integer spread.",
    }


def integrate(e, bits, n):
    from .edges_enclose import enclose

    m, b = enclose(e, bits)
    thresholds = cutoffs(b, True)
    l, u = Q(thresholds["possible_cut"]), Q(thresholds["guaranteed_cut"])
    if n is None:
        n = Q(3)
    check(2 < l <= u)
    return {
        "status": "below" if n < l else "above" if n > u else "unresolved",
        "epsilon": str(e),
        "rate": str(n),
        "bits": bits,
        "cells": 2**bits,
        "peak": list(map(str, m)),
        "normalized_box": [[str(x), str(y)] for x, y in b],
        "critical_interval": [str(l), str(u)],
        "scope": "Integer Darboux enclosures for P/ε², Q/ε² and R/ε² at the obstacle. Lean implications assume the reported intervals. No decision at a boundary touch.",
    }


def study(s):
    params = parse(s)
    fn = {"wave": wave, "moments": moments, "enclose": integrate}[s["mode"]]
    return {"format": FORMAT, "input": deepcopy(s), **fn(*params)}


def audit(r):
    from .edges_check import verify

    check(type(r) is dict and r.get("format") == FORMAT)
    try:
        check(lab.encode(study(r["input"])) == lab.encode(r), "Отчёт изменён")
        verify(r)
    except (LookupError, TypeError, AttributeError, ArithmeticError) as exc:
        raise ValueError("Повреждённый отчёт о пороге") from exc
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(r, extra):
    check(type(extra) is dict and extra and "mode" not in extra)
    return study(audit(r)["input"] | extra)


def summary(r):
    print("Масштаб", r["rate"], "· статус", r["status"])
    if "critical_interval" in r:
        l, u = map(Q, r["critical_interval"])
        print(
            "Границы порога с округлением наружу",
            f"[{floor(l * 10**7) / 10**7:.7f}, {ceil(u * 10**7) / 10**7:.7f}]",
        )
        print("Lean проверяет вывод при условии верности интервалов интегрирования")
    elif "epsilon" in r:
        a, b = r["first_integer_bounds"]
        print("Первый целый масштаб", a if a == b else f"в пределах [{a}, {b}]")
        if r["status"] == "unresolved":
            print("Для вывода по этим оценкам недостаточно данных")
        if r["mu_if_matched"]:
            print("Необходимый интервал μ", "[" + ", ".join(r["mu_if_matched"]) + "]")
    else:
        print("Первый возможный целый масштаб", r["first_possible"])
        print("Первый гарантированный целый масштаб", r["first_guaranteed"])
        if r["recommended"]:
            print("В первую очередь уточнить", r["recommended"])


def main(argv):
    from . import edges_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "edges",
        "Найти порог для двух краёв импульса и проверить чувствительность",
        study=study,
        replay=replay,
        audit=audit,
        observe=observe,
        summary=summary,
        proofs=edges_lean,
    )
