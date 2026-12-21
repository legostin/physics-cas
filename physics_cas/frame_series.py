"""Taylor profiles in canonical scalar distance, with exact coefficients."""

import sympy as sp


def product(a, b, n):
    return [sum(a[j] * b[k - j] for j in range(k + 1)) for k in range(n + 1)]


def power(a, exponent):
    """Expansion of a^exponent at a positive constant, from a b' = exponent a' b."""
    out = [a[0] ** exponent]
    for k in range(1, len(a)):
        out.append(
            sum(((exponent + 1) * j - k) * a[j] * out[k - j] for j in range(1, k + 1)) / (k * a[0])
        )
    return out


def expand(f, x, n):
    num, den = (sp.Poly(p, x, domain=sp.QQ) for p in sp.cancel(f).as_numer_denom())
    values = []
    for k in range(n + 1):
        values.append(
            (num.nth(k) - sum(den.nth(i) * values[k - i] for i in range(1, k + 1))) / den.nth(0)
        )
    return values


def compose(f, inner, n):
    result = [sp.S.Zero] * (n + 1)
    for term in reversed(f[: n + 1]):
        result = product(result, inner, n)
        result[0] += term
    return result


def canonical(theory, n):
    """Use normalized distance u = s / sqrt(J(0)) internally to stay rational."""
    x = theory.variable
    j = expand(theory.metric, x, n)
    speed = power([v / j[0] for v in j], sp.Rational(1, 2))
    distance = [sp.S.Zero] + [v / (k + 1) for k, v in enumerate(speed[:-1])]
    inverse = [sp.S.Zero, sp.S.One]
    for k in range(2, n + 1):
        inverse.append(-compose(distance, inverse + [sp.S.Zero], k)[k])
    if compose(distance, inverse, n) != [0, 1] + [0] * (n - 1):
        raise ArithmeticError("Неверное обращение ряда")
    B = expand(theory.B, x, n)
    series = {}
    for key, f, p in theory.channels:
        normalized = power([v / B[0] for v in B], -p)
        values = compose(product(expand(f, x, n), normalized, n), inverse, n)
        series[key] = tuple(
            sp.factor(c * B[0] ** (-p) * j[0] ** (-sp.Rational(i, 2))) for i, c in enumerate(values)
        )
    maps = {
        "distance": [str(v * sp.sqrt(j[0])) for v in distance],
        "inverse_distance": [str(v * j[0] ** (-sp.Rational(k, 2))) for k, v in enumerate(inverse)],
    }
    return series, maps


def mismatch(left, right, sign, degree):
    for i in range(len(left["gauge"])):
        for key in left:
            a, b = left[key][i], sign**i * right[key][i]
            # Coefficients are signed rational multiples of rational powers
            # of positive rationals. Compare magnitudes without floating point.
            if a != b and (sp.sign(a) != sp.sign(b) or a ** (2 * degree) != b ** (2 * degree)):
                return {
                    "channel": key,
                    "order": i,
                    "left": str(a),
                    "oriented_right": str(b),
                    "difference": str(sp.simplify(a - b)),
                }
    return None
