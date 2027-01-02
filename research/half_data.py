"""Generate exact observations of a rotating determinant, before fitting."""

from fractions import Fraction as F
from itertools import permutations, product

from sympy import QQ_I

from physics_cas import copy_algebra as alg

I = alg.INDEX


def conj(z):
    return QQ_I(z.x, -z.y)


def star(q):
    return alg.mat(lambda i, j: conj(q[j][i]))


def sign(p):
    return (-1) ** sum(p[i] > p[j] for i in I for j in range(i + 1, 3))


def determinant(q):
    return sum(sign(p) * q[0][p[0]] * q[1][p[1]] * q[2][p[2]] for p in permutations(I))


def qmatrix(row):
    x, y, u, v, w = [QQ_I(*seq) for seq in row]
    return [[x, u, v], [u, y, w], [v, w, -x - y]]


def parts(q, c):
    s = star(q)
    a, b = alg.multiply(s, q), alg.multiply(q, s)
    p = alg.trace(a)
    alg.check(not p.y)
    d = determinant(q)
    mu = alg.trace(alg.multiply(alg.multiply(q, q), s))
    center = alg.mat(lambda i, j: (2 * p / 3 if i == j else 0) - a[i][j] - b[i][j])
    v = sum(alg.squared(z) for row in center for z in row)
    cn = alg.squared(c)
    cross = d * conj(c) ** 3
    forms = [cn**3, alg.squared(d), F(str(cross.x)), alg.squared(mu), cn * v]
    norm = F(str(p.x))
    forms.extend([norm**3, norm * v, cn * norm**2, cn**2 * norm])
    # (2 - 2 k) P I - Q*Q - QQ* + |c|² I - u c Q* - u^(-1) conj(c) Q.
    coeff = {
        (-1, 0): alg.mat(lambda i, j: -conj(c) * q[i][j]),
        (1, 0): alg.mat(lambda i, j: -c * s[i][j]),
        (0, 0): alg.mat(lambda i, j: (2 * p + c * conj(c) if i == j else 0) - a[i][j] - b[i][j]),
        (0, 1): alg.mat(lambda i, j: -2 * p if i == j else alg.ZERO),
    }
    return forms, coeff


def measure(q, c):
    """Laurent coefficient simulation using at most three powers in either direction."""
    forms, coeff = parts(q, c)
    weights = {}
    for factors in product(coeff, repeat=3):
        m = sum(x for x, _ in factors)
        power = sum(x for _, x in factors)
        mixed = [coeff[key][i] for i, key in enumerate(factors)]
        weights[m, power] = weights.get((m, power), alg.ZERO) + determinant(mixed)
    rhs = {}
    for order in range(1, 5):
        sums = [
            sum((x for (m, k), x in weights.items() if k == p and m % order == 0), alg.ZERO)
            for p in range(4)
        ]
        alg.check(all(not s.y for s in sums))
        rhs[order] = [F(str(s.x)) for s in sums]
    return forms, rhs


def samples():
    z = (0, 0)
    a, b = (1, 0), (0, 1)
    rows = [
        ([z, z, z, z, z], a),
        ([a, z, z, z, z], z),
        ([a, a, z, z, z], z),
        ([z, z, a, b, z], a),
        ([a, a, z, z, z], a),
        ([a, b, z, z, z], z),
        ([a, b, z, z, z], a),
        ([a, b, a, z, b], b),
        ([(1, -1), a, z, b, a], (1, 1)),
        ([b, b, z, a, z], (1, -1)),
        ([a, (-1, -1), b, a, z], z),
        ([a, b, (1, 1), a, (0, -1)], (2, 1)),
    ]
    return [(qmatrix(row), QQ_I(*c)) for row, c in rows]
