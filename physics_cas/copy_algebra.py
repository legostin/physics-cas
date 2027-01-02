"""Pointwise symmetric-square tests over exact complex rationals."""

from fractions import Fraction as Q
from itertools import product

from sympy import QQ_I

from .rescale import rat

ZERO = QQ_I(0)
I = QQ_I(0, 1)
INDEX = range(3)


def check(condition, message="Проверьте параметры разложения"):
    if not condition:
        raise ValueError(message)


def scalar(value):
    if type(value) is list:
        check(len(value) == 2, "Для комплексной амплитуды задайте [Re, Im]")
        return QQ_I(*map(rat, value))
    return QQ_I(rat(value))


def pair(z):
    return [str(z.x), str(z.y)]


def squared(z):
    return Q(str(z.x)) ** 2 + Q(str(z.y)) ** 2


def mat(f):
    return [[f(i, j) for j in INDEX] for i in INDEX]


def trace(q):
    return sum(q[i][i] for i in INDEX)


def multiply(q, r):
    return mat(lambda i, j: sum(q[i][k] * r[k][j] for k in INDEX))


def read_matrix(raw):
    check(
        type(raw) is list
        and len(raw) == 3
        and all(type(row) is list and len(row) == 3 for row in raw),
        "Нужна матрица 3 × 3",
    )
    q = mat(lambda i, j: rat(raw[i][j]))
    check(q == mat(lambda i, j: q[j][i]), "Ожидается симметричная матрица")
    check(not trace(q), "След каждой матрицы должен равняться нулю")
    return q


def tensor(raw):
    e = read_matrix(raw["electric"])
    h = read_matrix(raw["magnetic"]) if "magnetic" in raw else mat(lambda i, j: Q(0))
    return mat(lambda i, j: QQ_I(e[i][j], h[i][j]))


def wave(d, n):
    return [[2 * d, ZERO, ZERO], [ZERO, n - d, I * n], [ZERO, I * n, -n - d]]


def make(a, z):
    delta = a * sum(v**2 for v in z) / 3
    return mat(lambda i, j: a * z[i] * z[j] - (delta if i == j else ZERO))


def table(q):
    return mat(lambda i, j: pair(q[i][j]))


def classify(q):
    q2 = multiply(q, q)
    second = trace(q2)
    third = trace(multiply(q2, q))
    root = third / second if second else ZERO
    lifted = mat(lambda i, j: q[i][j] + (root if i == j else ZERO))
    # With a zero diagonal, the i = j minors test every off-diagonal square.
    base = {
        "matrix": table(q),
        "quadratic": pair(second),
        "cubic": pair(third),
        "passes_scalar_test": second**3 == 6 * third**2,
        "shift": pair(root),
    }
    for i, j, k in product(INDEX, repeat=3):
        diff = lifted[i][j] * lifted[k][k] - lifted[i][k] * lifted[j][k]
        if diff:
            return base | {
                "single": False,
                "failed_minor": {"indices": [i, j, k], "difference": pair(diff)},
            }
    pivot = next((k for k in INDEX if lifted[k][k]), None)
    if pivot is None:
        a, z = QQ_I(1), [ZERO] * 3
    else:
        a, z = 1 / lifted[pivot][pivot], [lifted[i][pivot] for i in INDEX]
    check(make(a, z) == q, "Ошибка восстановления тензора")
    return base | {
        "single": True,
        "witness": {"pivot": pivot, "coefficient": pair(a), "vector": [pair(v) for v in z]},
    }
