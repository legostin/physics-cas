"""Sharp noise limits and finite designs for two-channel polynomial tests."""

import json
from copy import deepcopy
from fractions import Fraction as Q
from math import ceil, comb, floor

from . import lab
from .rescale import rat

FORMAT = "physics-cas/sampling/1"
LOW = Q("3.14159265358979323846")
HIGH = Q("3.14159265358979323847")
PI_VALUES = {Q(0): Q(0), Q(1, 6): Q(1, 2), Q(1, 2): Q(1)}


def check(ok, msg="Проверьте параметры плана измерений"):
    if not ok:
        raise ValueError(msg)


def parse(data):
    check(
        type(data) is dict and {"degree"} <= data.keys() <= {"degree", "error", "angle", "budget"}
    )
    check(("error" in data) ^ ("angle" in data), "Задайте только error или angle")
    d = data["degree"]
    check(type(d) is int and d > 0, "Нужна целая степень d ≥ 1")
    mode = "angle" if "angle" in data else "error"
    value = rat(data[mode])
    check(
        value >= 0 and (mode == "error" or value <= Q(1, 2)), "Нужны error ≥ 0 или 0 ≤ angle ≤ 1/2"
    )
    budget = data.get("budget")
    if "budget" in data:
        check(
            type(budget) is int and budget >= 0, "Бюджет должен быть целым неотрицательным числом"
        )
    return d, mode, value, budget


class Indeterminate(ArithmeticError):
    """The fixed proven bounds on π and finite Taylor bounds did not decide a sign."""


def _partial(x, n):
    term = total = x
    for j in range(1, n):
        term *= -x * x / (2 * j * (2 * j + 1))
        total += term
    return total


def compare(mode, value, r):
    """Prove value < sin(π r) or its weak converse, 0 ≤ r ≤ 1/2."""
    check(0 <= r <= Q(1, 2))
    if mode == "angle" or r in PI_VALUES:
        limit = r if mode == "angle" else PI_VALUES[r]
        return {
            "ratio": str(r),
            "less": value < limit,
            "method": mode if mode == "angle" else "known",
        }
    if value == 0:
        return {"ratio": str(r), "less": True, "method": "positive"}
    for k in range(8):
        scale = 10 ** min(20, 3 + 3 * k)
        lo, hi = Q(floor(LOW * r * scale), scale), Q(ceil(HIGH * r * scale), scale)
        if lo > 0 and value <= _partial(lo, 2 * k + 2):
            return {"ratio": str(r), "less": True, "method": "taylor", "x": str(lo), "k": k}
        if hi <= LOW / 2 and _partial(hi, 2 * k + 1) <= value:
            return {"ratio": str(r), "less": False, "method": "taylor", "x": str(hi), "k": k}
    raise Indeterminate(str(r))


def _rounds(d, mode, value):
    # The threshold test has already passed. Doubling is bounded in angle
    # mode by direct rational division, even for very small gaps.
    def test(q):
        return compare(mode, value, Q(q, 2 * (d * q + 1)))

    if mode == "angle":
        q = floor(2 * value / (1 - 2 * d * value)) + 1
    else:
        a, q = 0, 1
        while not test(q)["less"]:
            a, q = q, 2 * q
        while q - a > 1:
            mid = (a + q) // 2
            if test(mid)["less"]:
                q = mid
            else:
                a = mid
    return q, test(q - 1), test(q)


def false_law(d):
    # Sparse integer coefficients of Im((X+iY)^d). Keep huge degrees symbolic.
    law = {"formula": "Im((X+iY)^d)", "degree": d}
    if d <= 128:
        law["terms"] = [
            {"X": d - j, "Y": j, "coefficient": (-1) ** (j // 2) * comb(d, j)}
            for j in range(1, d + 1, 2)
        ]
    return law


def decision(budget, lower, upper):
    if budget is None:
        return "optimal" if lower == upper else "bounded"
    if budget < lower:
        return "insufficient"
    if budget >= upper:
        return "sufficient"
    return "gap"


def study(data):
    d, mode, value, budget = parse(data)
    n = (d + 1) * (d + 2) // 2
    out = {
        "format": FORMAT,
        "input": deepcopy(data),
        "dimension": n,
        "threshold_pi": str(Q(1, 2 * d)),
        "error_model": "independent closed disks of radius error times the true pair norm",
    }
    try:
        boundary = compare(mode, value, Q(1, 2 * d))
        out["boundary"] = boundary
        if not boundary["less"]:
            return out | {"status": "impossible", "alias": false_law(d), "scope": "every dataset"}
        q, last, nxt = _rounds(d, mode, value)
    except Indeterminate as exc:
        return out | {"status": "precision_limited", "undecided_pi": str(exc)}
    m = d * q + 1
    lower = max(n, m)
    upper = d * (d + 1) // 2 + m
    return out | {
        "status": decision(budget, lower, upper),
        "homogeneous_minimum": m,
        "lower": lower,
        "upper": upper,
        "rounds": q,
        "previous": last,
        "selected": nxt,
        "scope": "lower is universal. Upper requires arbitrarily large samples on every ray",
        "design": {
            "orders_below_d": "one sample for order zero, k+1 rays for each 1 <= k < d",
            "last_row": m,
            "angles": "j*pi/row_size for j=0,...,row_size-1",
            "radii": "sufficiently large after all previous rows, no numerical clock supplied",
        },
    }


def audit(r):
    from .sampling_check import verify

    check(type(r) is dict and r.get("format") == FORMAT)
    try:
        check(lab.encode(r) == lab.encode(study(r["input"])), "Отчёт о плане измерений изменён")
        verify(r)
    except (LookupError, TypeError, AttributeError, ArithmeticError) as exc:
        raise ValueError("Повреждённый отчёт о плане измерений") from exc
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(r, extra):
    check(type(extra) is dict and extra and extra.keys() <= {"error", "budget", "angle"})
    data = deepcopy(audit(r)["input"])
    if "angle" in extra:
        data.pop("error", None)
    if "error" in extra:
        data.pop("angle", None)
    return study(data | extra)


def summary(r):
    print(
        "Степень", r["input"]["degree"], "· порог sin(π ×", r["threshold_pi"] + ") ·", r["status"]
    )
    if r["status"] == "impossible":
        print("Допустимые ошибки могут имитировать", r["alias"]["formula"], "= 0 на любых данных")
    elif r["status"] == "precision_limited":
        print("Рациональных границ не хватило для сравнения при угле π ×", r["undecided_pi"])
    else:
        print("Минимум для однородных законов", r["homogeneous_minimum"])
        print("Для всех степеней от 0 до d нужно не менее", r["lower"], "· достаточно", r["upper"])
        print(
            "Гарантия требует неограниченных радиусов на каждом луче и последовательного выбора рядов"
        )


def main(argv=None):
    from . import sampling_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "sampling",
        "Проверить устойчивость поиска ложного закона к шуму",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=sampling_lean,
    )
