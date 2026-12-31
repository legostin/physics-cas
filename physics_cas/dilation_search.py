"""Find all lines reducing nuisance weights to two powers.

For an affinely spanning nuisance family, solve one binary system in an
affine basis, then check every remaining row over the rationals. The
search is independent of a cutoff on integer directions or exponents.
"""

import math
import re
from fractions import Fraction as Q
from itertools import product

from sympy import Matrix

from .casimir_shells import check

# Weights in i,j,u, including the Einstein-frame volume factor.
LEADING = [
    [1, 1, 6],  # l² (1+dw²)/4
    [3, 1, 6],  # H
    [3, 1, 7],  # P
    [1, 3, 7],  # Q
    [3, 3, 7],  # b²
    [3, 3, 8],  # last square
    [1, 1, 7],  # minus the winding term
]
CROSS = [2, 2, 6]
SQUARE = [3, 3, 6]
BULK = [9, 9, 14]
WALL = [1, 1, "28/3"]


def number(x):
    check(
        (type(x) is int and abs(x) <= 10**6)
        or (isinstance(x, str) and re.fullmatch(r"-?\d{1,7}(/[1-9]\d{0,5})?", x)),
        "Нужны малые целые или точные дроби",
    )
    return Q(x)


def read(s):
    fields = {"mode", "nuisance", "negative", "positive", "probes"}
    check(isinstance(s, dict) and set(s) == fields and s["mode"] == "search")
    rows = s["nuisance"]
    probes = s["probes"]
    check(isinstance(rows, list) and 2 <= len(rows) <= 96)
    check(isinstance(probes, list) and len(probes) <= 32)
    check(isinstance(rows[0], list) and 1 <= len(rows[0]) <= 9)
    n = len(rows[0])
    data = [*rows, s["negative"], s["positive"], *probes]
    check(all(isinstance(v, list) and len(v) == n for v in data), "Проверьте размерность весов")
    return [tuple(map(number, v)) for v in data], len(rows)


def dot(a, b):
    return sum(v * x for v, x in zip(a, b, strict=True))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def primitive(line, orientation):
    d = math.lcm(*(q.denominator for q in line))
    a = [int(x * d) for x in line]
    g = math.gcd(*a)
    if (dot(orientation, a) or next(k for k in a if k)) < 0:
        g = -g
    return [x // g for x in a]


def witness(rows, m, line):
    direction = primitive(line, sub(rows[m + 1], rows[m]))
    powers = [dot(d, direction) for d in rows]
    b, c = sorted(set(powers[:m]))
    weights = [(p - b) * (p - c) for p in powers]
    wa, wk = weights[m : m + 2]
    return {
        "direction": direction,
        "roots": [str(b), str(c)],
        "powers": list(map(str, powers)),
        "residues": list(map(str, weights)),
        "energy_coefficient": str(b * c),
        "ratio_floor": str(wa / wk) if min(wa, wk) > 0 and b * c >= 0 else None,
    }


def search(s):
    rows, m = read(s)
    n = len(rows[0])
    diff = [sub(r, rows[0]) for r in rows[:m]]
    pivots = Matrix(diff).T.rref()[1]
    check(
        len(pivots) == n,
        "Веса устраняемых членов должны аффинно порождать всё пространство",
    )
    inverse = Matrix([diff[i] for i in pivots]).inv().tolist()
    inv = [[Q(v) for v in row] for row in inverse]
    lines, rejected = [], []
    for bits in product((0, 1), repeat=n):
        if not any(bits):
            continue
        line = [dot(a, bits) for a in inv]
        for pos, row in enumerate(diff):
            q = dot(row, line)
            if q not in (0, 1):
                rejected.append({"rhs": list(bits), "row": pos, "value": str(q)})
                break
        else:
            lines.append(witness(rows, m, line) | {"rhs": list(bits)})
    return {
        "status": "separated" if any(w["ratio_floor"] for w in lines) else "unresolved",
        "basis": [0, *pivots],
        "inverse": [list(map(str, x)) for x in inv],
        "candidates": 2**n - 1,
        "lines": lines,
        "rejected": rejected,
    }
