"""Two asymptotes constrain arbitrarily high degree on the positive quadrant.

Normalize an isolated term to 1. The two relative exponent vectors must
be (p,-p) and (m r,-n r) when the high limit is y~b x and the low limit
is y~d x^(m/n), for d>0 unspecified, 0<m<n coprime. The coefficient of
the first term is forced to be b^p. Test C=(y^n/x^m)^r (1-(b x/y)^p).
"""

from fractions import Fraction as Q
from math import gcd

from .bridge_models import num
from .contrast import Limit
from .enclose_family import Band
from .implicit_models import check

CAP = 32


def corners(data, m, n, b):
    for name, (x, y) in data.items():
        yield name, (y.lo**n / x.hi**m, b * x.hi / y.lo), (y.hi**n / x.lo**m, b * x.lo / y.hi)


def value(point, p, r):
    a, t = point
    return a**r * (1 - t**p)


def show(x):
    if max(x.numerator.bit_length(), x.denominator.bit_length()) > 13000:
        raise Limit("Слишком велика дробь для проверки пределов")
    return str(x)


def solve(rows):
    # B bounds the upper scale in one row. Any other row with A>B
    # and T<1 supplies a strict obstruction for an entire upper quadrant.
    ref, (_, (b, _)) = min(rows.items(), key=lambda item: item[1][1][0])
    for name, (_, (_, v)) in rows.items():
        if v >= 1:
            return {"status": "excluded", "above_line": name, "models": {}}

    stronger = [(key, a / b, u) for key, ((a, u), _) in rows.items() if a > b and u < 1]

    def cutoff(first):
        if not stronger:
            return None
        for k in range(2, CAP + 1):
            p, r = (k, 1) if first else (1, k)
            ratio, name = max((value((scale, u), p, r), key) for key, scale, u in stronger)
            if ratio > 1:
                return {"start": [p, r], "rows": [ref, name], "ratio": show(ratio)}
        return None

    p_cut, r_cut = cutoff(True), cutoff(False)
    p_max = p_cut["start"][0] - 1 if p_cut else CAP
    r_max = r_cut["start"][1] - 1 if r_cut else CAP
    models = {}
    for p in range(1, p_max + 1):
        for r in range(1, r_max + 1):
            left = max(Q(0), max(value(lo, p, r) for lo, _ in rows.values()))
            right = min(value(hi, p, r) for _, hi in rows.values())
            if left <= right and right > 0:
                models[f"{p},{r}"] = {
                    "range": [show(left), show(right)],
                    "point": show((left + right) / 2),
                }
    complete = bool(p_cut and r_cut)
    return {
        "status": ("complete" if models else "excluded") if complete else "unresolved",
        "p_cut": p_cut,
        "r_cut": r_cut,
        "tested": [p_max, r_max],
        "models": models,
    }


def analyze(problem, setting):
    check(len(problem.names) == 2 and isinstance(setting, list) and len(setting) == 3)
    m, n, b = setting
    check(type(m) is int and type(n) is int and 0 < m < n <= 8 and gcd(m, n) == 1)
    b = num(b)
    check(b > 0)
    train = {k: (a, c) for k, a, c in corners(problem.train, m, n, b)}
    result = {"training": solve(train)}
    if problem.opened:
        extra = {k: (a, c) for k, a, c in corners(problem.opened, m, n, b)}
        joint = solve(train | extra)
        result["joint"] = joint
        result["frozen"] = [
            key
            for key, record in result["training"]["models"].items()
            if key in joint["models"]
            and Band.parse(joint["models"][key]["range"]).contains(Q(record["point"]))
        ]
    return result
