"""What is knowable about the nearest square from P and complex tr(Q²)?"""

from fractions import Fraction as Q
from math import isqrt

from . import copy_algebra as alg
from .copy_algebra import check
from .copy_bounds import digits
from .rescale import rat

READINGS = {"power", "real", "imag"}
OPTIONS = {"absolute_sq", "error", "error_sq", "bits"}


def interval(x):
    if type(x) is list:
        check(len(x) == 2, "Ожидается число или замкнутый интервал [от, до]")
        lo, hi = map(rat, x)
        check(lo <= hi, "Левая граница выше правой")
        return lo, hi
    q = rat(x)
    return q, q


def magnitude(q, bits):
    """An exact result for rational square roots, otherwise an absolute enclosure."""
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    if Q(a, b) ** 2 == q:
        return Q(a, b), Q(a, b)
    u = 2**bits
    k = isqrt((q.numerator * u * u) // q.denominator)
    return Q(k, u), Q(k + 1, u)


def summarize(data):
    check(
        READINGS | {"mode"} <= data.keys() <= READINGS | OPTIONS | {"mode"},
        "Укажите power, real и imag",
    )
    check(not {"error", "error_sq"} <= data.keys(), "Выберите error или error_sq")
    p, x, y = (interval(data[k]) for k in ("power", "real", "imag"))
    hi = p[1]
    nearest = [max(l, min(0, h)) for l, h in (x, y)]
    q = sum((v * v for v in nearest), Q(0))
    a = rat(data.get("absolute_sq", 0))
    r = rat(data.get("error_sq", data.get("error", 0)))
    check(min(a, r) >= 0, "Отрицательный допуск")
    k = r * r if "error" in data else r
    bits = digits(data)
    viable = hi >= 0 and q <= hi**2
    base = {
        "intervals": [list(map(str, v)) for v in (p, x, y)],
        "corner_trace": list(map(str, nearest)),
        "corner_abs_sq": str(q),
        "allowance": {"absolute_sq": str(a), "relative_sq": str(k)},
        "compatible_exists": viable,
    }
    if not viable:
        return base | {"status": "inconsistent", "excluded_exists": False, "maximum_sq": None}
    # Test the sign before squaring. Decisions never use the display enclosure.
    threshold = 2 * hi - 4 * (a + k * hi)
    miss = threshold > 0 and threshold**2 > q
    s, t = magnitude(q, bits)
    lower = max(hi / 4, hi / 2 - t / 4)
    upper = hi / 2 - s / 4
    return base | {
        "status": "ambiguous" if miss else "always_compatible",
        "excluded_exists": miss,
        "maximum_sq": {
            "constant": str(hi / 2),
            "subtract_sqrt": str(q / 16),
            "bounds": [str(lower), str(upper)],
        },
    }


def forget(row, extra):
    """Retain the power and full quadratic trace when dropping the tensor."""
    check(extra.keys() <= OPTIONS | {"mode"})
    power = sum(alg.squared(alg.scalar(v)) for line in row["matrix"] for v in line)
    x, y = row["quadratic"]
    return {"power": str(power), "real": x, "imag": y} | extra


def summary(row):
    if row["status"] == "inconsistent":
        print("Измерения несовместимы с симметричным тензором с нулевым следом.")
        return
    m = row["maximum_sq"]
    print(
        "Возможен любой минимальный квадрат ошибки от 0 до",
        f"{m['constant']} − √({m['subtract_sqrt']})",
    )
    if m["bounds"][0] == m["bounds"][1]:
        print("Точная верхняя граница", m["bounds"][0])
    else:
        print("Верхняя граница лежит в [" + ", ".join(m["bounds"]) + "]")
    if row["excluded_exists"]:
        print("При тех же показаниях один вход допускает одно поле, другой исключает его.")
    else:
        print("Все подходящие входы допускают одно поле с заданной точностью.")
