"""Checks via SymPy matrices and a separate polynomial sign calculation."""

from fractions import Fraction as Q

from sympy import I, Matrix, Rational, eye, simplify, sqrt, trace

from .copy_algebra import check


def z(pair):
    return Rational(pair[0]) + I * Rational(pair[1])


def verify(r):
    if r["input"]["mode"] == "discover":
        from .copy_discover import verify as verify_discovery

        return verify_discovery(r)
    if r["input"]["mode"] == "summary":
        return verify_summary(r)
    if r["input"]["mode"] == "uniform":
        data = r["input"]
        v = Rational(data["error"]) ** 2 if "error" in data else Rational(data["error_sq"])
        check(
            v == Rational(r["relative_budget_sq"])
            and Rational(r["sharp_limit_sq"]) == Rational(1, 2)
        )
        check(r["status"] == ("always_compatible" if v >= Rational(1, 2) else "can_reject"))
        return
    if r["input"]["mode"] == "field":
        eps, scale = Q(r["input"]["error"]), Q(r["scale"])
        lo, hi = map(Q, r["parameter"])
        check(0 <= lo <= hi <= 1)

        def diff(x):
            return x**6 - x**4 - x**2 + 1 - eps**2

        check(diff(lo) >= 0 >= diff(hi))
        check(list(map(Q, r["intensity"])) == [scale * (x + x**3) / 4 for x in (lo, hi)])
        check(
            r["status"]
            == ("zero_floor" if eps == 1 else ("positive_floor" if lo else "lower_unresolved"))
        )
        return
    q = Matrix(3, 3, lambda i, j: z(r["matrix"][i][j]))
    check(q == q.T and not trace(q))
    i, j = map(z, (r["quadratic"], r["cubic"]))
    check(not simplify(i - trace(q * q)) and not simplify(j - trace(q * q * q)))
    check(r["passes_scalar_test"] == (not simplify(i**3 - 6 * j**2)))
    t = z(r["shift"])
    check(not simplify(t - (j / i if i else 0)))
    a = q + t * eye(3)
    check(r["single"] == (a.rank() <= 1))
    if r["single"]:
        witness = r["witness"]
        v = Matrix([z(p) for p in witness["vector"]])
        m = v * v.T
        k = z(witness["coefficient"])
        check(k and (q - k * (m - trace(m) * eye(3) / 3)).applyfunc(simplify).is_zero_matrix)
    else:
        cert = r["failed_minor"]
        p, k, t = cert["indices"]
        diff = simplify(a[p, k] * a[t, t] - a[p, t] * a[k, t])
        check(diff and not simplify(diff - z(cert["difference"])))
    if r["input"]["mode"] == "tensor":
        check(r["status"] == ("single" if r["single"] else "excluded"))
    if r["input"]["mode"] == "wave":
        data = r["input"]
        d, n = map(z, r["effective"])

        def amp(v):
            return z(v) if type(v) is list else Rational(v)

        check(d == amp(data["d"]) and n == Rational(data.get("boost", 1)) ** 2 * amp(data["n"]))
        v = Matrix([0, 1, I])
        check((q - d * Matrix.diag(2, -1, -1) - n * v * v.T).applyfunc(simplify).is_zero_matrix)
        check(simplify(trace(q * q.conjugate().T) - Rational(r["norm_sq"])) == 0)
        A, B = map(Q, r["squared_amplitudes"])
        check(simplify(A - d * d.conjugate()) == 0 and simplify(B - n * n.conjugate()) == 0)
        low, high = map(Q, r["distance_sq"])
        check(0 <= low <= high <= 4 * B)
        gap = 27 * A**3 - 54 * A * A * B + 27 * A * B * B - 8 * B**3
        check(Q(r["gap"]) == gap)
        if r["branch"] == "transverse":
            check(gap < 0 and A * B > 0)
            lo, hi = map(Q, r["squared_tilt"])
            check(0 <= lo <= hi <= 1)

            def residual(x):
                return 36 * B * x**3 + (24 * B + 18 * A) * x * x + 4 * B * x - 9 * A * (x**4 + 1)

            check(residual(lo) <= 0 <= residual(hi))
            for x, bound in ((lo, low), (hi, high)):
                cost = 9 * A * (x**3 + 6 * x * x + x) / (9 * x * x + 6 * x + 1)
                check(bound == min(4 * B, cost))
        elif r["branch"] == "axial":
            check(gap >= 0 and low == high == 4 * B)
        else:
            check(r["branch"] == "perfect" and r["single"] and low == high == 0)
        if "error" in data or "absolute_sq" in data:
            paid = (
                Q(data["absolute_sq"])
                if "absolute_sq" in data
                else Q(data["error"]) ** 2 * Q(r["norm_sq"])
            )
            check(Q(r["budget_sq"]) == paid)
            check(
                {
                    "excluded": paid < low,
                    "compatible": paid >= high,
                    "undecided": low <= paid < high,
                }.get(r["status"], False)
            )
        else:
            check("budget_sq" not in r and r["status"] == "bounded")


def verify_summary(r):
    """Rebuild the intervals and compare the algebraic endpoints directly."""
    d = r["input"]
    P, X, Y = (
        [Rational(i) for i in d[n]] if isinstance(d[n], list) else [Rational(d[n])] * 2
        for n in ("power", "real", "imag")
    )
    check(r["intervals"] == [list(map(str, row)) for row in (P, X, Y)])

    def closest(v):
        return 0 if v[0] <= 0 <= v[1] else min(v, key=abs)

    x, y = closest(X), closest(Y)
    check(r["corner_trace"] == [str(x), str(y)])
    length = sqrt(x * x + y * y)
    check(length**2 == Rational(r["corner_abs_sq"]))
    u = Rational(d.get("absolute_sq", 0))
    k = Rational(d["error"]) ** 2 if "error" in d else Rational(d.get("error_sq", 0))
    check(r["allowance"] == {"relative_sq": str(k), "absolute_sq": str(u)})
    p = P[1]
    if p < length:
        check(r["status"] == "inconsistent" and r["maximum_sq"] is None)
        check(r["compatible_exists"] is False and r["excluded_exists"] is False)
        return
    extreme = p / 2 - length / 4
    info = r["maximum_sq"]
    check(extreme == Rational(info["constant"]) - sqrt(Rational(info["subtract_sqrt"])))
    l, h = map(Rational, info["bounds"])
    check(p / 4 <= l <= extreme <= h <= p / 2 and h - l <= Q(1, 2 ** (2 + d.get("bits", 48))))
    miss = bool(u + k * p < extreme)
    check(r["compatible_exists"] is True and r["excluded_exists"] is miss)
    check(r["status"] == ("ambiguous" if miss else "always_compatible"))
