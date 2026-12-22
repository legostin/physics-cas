"""Exact normal coordinates of an identified matrix, without injected modes."""

from fractions import Fraction as Q
from math import gcd, lcm

import sympy as sp

from .feedback_models import check


def modes(p, entries):
    n = len(p.fields)
    coeff = []
    for i in range(n):
        for j in range(n):
            lo, hi = entries[p.names[p.index(i, j)]]["range"]
            if lo != hi:
                return None
            coeff.append(Q(lo))
    a = sp.Matrix(n, n, coeff)
    # Only report rational left eigenvectors. No arithmetic on approximate roots.
    result = []
    basis = []
    for value in sorted(a.charpoly().as_poly().ground_roots()):
        for row in (a.T - value * sp.eye(n)).nullspace():
            scale = lcm(*(int(x.q) for x in row))
            ints = [int(x * scale) for x in row]
            div = gcd(*ints) * (1 if next(x for x in ints if x) > 0 else -1)
            v = [x // div for x in ints]
            check(a.T * sp.Matrix(v) == value * sp.Matrix(v))
            basis.append(v)
            result.append({"rate": str(value), "coordinate": list(map(str, v))})
    check(sp.Matrix(basis).rank() == len(basis))
    return {"complete": len(result) == n, "rational": result}
