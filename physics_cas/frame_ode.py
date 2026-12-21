"""Search for rational dependencies between a canonical profile and its log derivative."""

from dataclasses import dataclass

import sympy as sp


def degree(f, x):
    return max(sp.degree(p, x) for p in f.as_numer_denom())


@dataclass(frozen=True)
class Relation:
    rate: object
    numerator: tuple
    denominator: tuple

    @property
    def obstruction(self):
        if not self.denominator:
            # A nonzero constant logarithmic slope cannot decay at infinity.
            return "constant_rate"
        if self.numerator[0] and self.denominator[0]:
            return "finite_limit"
        return None

    @property
    def coprime_test(self):
        # In the linear case (a U + b) L = c U + d the nonzero leading
        # coefficients also give a certificate by polynomial divisibility.
        return bool(len(self.denominator) == 2 and self.numerator[1] and self.denominator[1])

    def describe(self):
        return {
            "log_slope_squared": str(self.rate),
            "numerator": list(map(str, self.numerator)),
            "denominator": list(map(str, self.denominator)),
            "rational_obstruction": self.obstruction or ("coprime" if self.coprime_test else None),
            "coprime_test": self.coprime_test,
        }


def identify(u, metric, n, x):
    """Find U = P(L)/Q(L) if it exists, with L = (d log|U| / ds)^2/n^2.

    For nonconstant rational functions degrees multiply under composition.
    This fixes the degree of P/Q before setting up the homogeneous system.
    """
    if not u.has(x):
        return None
    rate = sp.cancel((u.diff(x) / u) ** 2 / (n**2 * metric))
    if not rate.has(x):
        return Relation(rate, (), ())
    k, r = divmod(degree(u, x), degree(rate, x))
    if r or not k:
        return None
    k = int(k)
    a, b = rate.as_numer_denom()
    f, g = u.as_numer_denom()
    basis = [sp.Poly(a**i * b ** (k - i), x, domain=sp.QQ) for i in range(k + 1)]
    cols = [sp.Poly(h, x, domain=sp.QQ) * v for h in (g, -f) for v in basis]
    rows = [[p.nth(i) for p in cols] for i in range(max(p.degree() for p in cols) + 1)]
    kernel = sp.Matrix(rows).nullspace()
    if not kernel:
        return None
    if len(kernel) != 1:
        raise ArithmeticError("Неоднозначная рациональная зависимость")
    v = kernel[0]
    scale = sp.ilcm(*(int(s.q) for s in v)) * sp.sign(next(s for s in v if s))
    values = tuple(scale * v)
    num, den = values[: k + 1], values[k + 1 :]
    if (
        not any(den)
        or not sum(
            (p * c for p, c in zip(cols, values, strict=True)), sp.Poly(0, x, domain=sp.QQ)
        ).is_zero
    ):
        raise ArithmeticError("Не подтверждена рациональная зависимость")
    return Relation(rate, num, den)
