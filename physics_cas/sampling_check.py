"""Independent rational validation of the two neighbouring cutoffs."""

from fractions import Fraction as Q
from math import factorial

from .sampling import check, parse


def comparison(proof, mode, e, r):
    check(proof["ratio"] == str(r) and 0 <= r <= Q(1, 2))
    less = proof["less"]
    check(type(less) is bool)
    method = proof["method"]
    if mode == "angle":
        check(method == "angle" and (e < r) == less)
    elif method == "known":
        exact = {Q(0): Q(0), Q(1, 6): Q(1, 2), Q(1, 2): Q(1)}
        check(r in exact and (e < exact[r]) == less)
    elif method == "positive":
        check(less and e == 0 and r > 0)
    else:
        check(method == "taylor" and r > 0)
        k, x = proof["k"], Q(proof["x"])
        check(type(k) is int and 0 <= k <= 7 and 0 < x < 2)
        lo = Q(314159265358979323846, 10**20)
        hi = lo + Q(1, 10**20)
        n = 2 * k + 1 + int(less)
        poly = sum((-1) ** j * x ** (2 * j + 1) / factorial(2 * j + 1) for j in range(n))
        check(x <= lo * r and e <= poly if less else hi * r <= x <= lo / 2 and poly <= e)
    return less


def verify(r):
    d, mode, e, budget = parse(r["input"])
    check(r["dimension"] * 2 == (d + 1) * (d + 2) and r["threshold_pi"] == str(Q(1, 2 * d)))
    if r["status"] == "precision_limited":
        check("lower" not in r and "upper" not in r and "alias" not in r)
        if "boundary" in r:
            check(comparison(r["boundary"], mode, e, Q(1, 2 * d)))
        return
    small = comparison(r["boundary"], mode, e, Q(1, 2 * d))
    if not small:
        check(r["status"] == "impossible" and r["alias"]["degree"] == d)
        if d <= 128:
            # Recurrence in the Gaussian integers instead of the binomial formula.
            real, imag = [1], [0]
            for _ in range(d):
                real, imag = (
                    [a - b for a, b in zip(real + [0], [0] + imag, strict=True)],
                    [a + b for a, b in zip(imag + [0], [0] + real, strict=True)],
                )
            check(
                r["alias"]["terms"]
                == [{"X": d - j, "Y": j, "coefficient": c} for j, c in enumerate(imag) if c]
            )
        return
    q, m = r["rounds"], r["homogeneous_minimum"]
    check(type(q) is int and q > 0 and m == d * q + 1 and r["design"]["last_row"] == m)
    check(not comparison(r["previous"], mode, e, Q(q - 1, 2 * (m - d))))
    check(comparison(r["selected"], mode, e, Q(q, 2 * m)))
    least, u = r["lower"], r["upper"]
    check(least == max(m, r["dimension"]) and u == r["dimension"] + d * (q - 1))
    if budget is not None:
        check(
            r["status"]
            == ("sufficient" if u <= budget else "gap" if least <= budget else "insufficient")
        )
    else:
        check(r["status"] == ("optimal" if q == 1 else "bounded"))
