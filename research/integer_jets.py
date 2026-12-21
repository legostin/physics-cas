"""Independent integer determinant check for the magnetic note, no CAS imports.

Rows start from the two expanded PDEs, differentiating monomials via Leibniz.
The determinant is an exterior product of rows. Exponents are packed in base
64 for x,y,a,b,c,d. Each coordinate has degree <= 2 per entry, at most
20 entries per term. Addition of packed exponents cannot carry.
"""

from collections import defaultdict
from math import comb, perm

X, Y, A, B, C, D = (64**i for i in range(6))
# (factor, monomial, differential orders in x and y)
FIRST = [(-1, Y, 2, 0), (1, Y, 0, 2), (2, X, 1, 1), (4, 0, 0, 1)]
SECOND = [
    (1, B, 2, 0),
    (-1, B, 0, 2),
    (1, D + X, 2, 0),
    (-1, D + X, 0, 2),
    (-2, C + X + Y, 2, 0),
    (2, C + X + Y, 0, 2),
    (-4, A, 1, 1),
    (2, D + Y, 1, 1),
    (2, C + 2 * X, 1, 1),
    (-2, C + 2 * Y, 1, 1),
    (4, D, 1, 0),
    (-8, C + Y, 1, 0),
    (8, C + X, 0, 1),
]


def entries(operator, i, j, columns):
    row = defaultdict(int)
    for coeff, power, dx, dy in operator:
        px, py = power % 64, power // 64 % 64
        for k in range(min(px, i) + 1):
            for m in range(min(py, j) + 1):
                derivative = (dx + i - k, dy + j - m)
                if derivative in columns:
                    slot = columns[derivative], power - k * X - m * Y
                    row[slot] += coeff * comb(i, k) * perm(px, k) * comb(j, m) * perm(py, m)
    return [(bit, monomial, value) for (bit, monomial), value in row.items() if value]


def determinant(order, first=None):
    """Return a sparse polynomial for the full matrix or one of the 12x12 minors."""
    if (order, first) not in {(5, None), (4, 0), (4, 1), (4, 2)}:
        raise ValueError("Expected 5 or 4 and a minor index")
    cols = [(n - j, j) for n in range(1, order + 1) for j in range(n + 1)]
    if first is not None:
        cols = [cols[first], *cols[3:]]
    bits = {col: 1 << index for index, col in enumerate(cols)}
    state = {0: {0: 1}}
    for n in range(order - 1):
        for j in range(n + 1):
            for op in (FIRST, SECOND):
                row = entries(op, n - j, j, bits)
                out = defaultdict(lambda: defaultdict(int))
                for occupied, polynomial in state.items():
                    for bit, monomial, coefficient in row:
                        if occupied & bit:
                            continue
                        sign = -1 if (occupied // bit).bit_count() % 2 else 1
                        target = out[occupied | bit]
                        for key, value in polynomial.items():
                            target[key + monomial] += sign * coefficient * value
                state = {mask: {k: v for k, v in poly.items() if v} for mask, poly in out.items()}
    full = (1 << len(bits)) - 1
    return {tuple(key // (64**i) % 64 for i in range(6)): v for key, v in state[full].items()}


if __name__ == "__main__":
    poly = determinant(5)
    print(f"Jet 5, {len(poly)} nonzero coefficients")
    for xy in ((13, 2), (12, 3), (12, 2), (7, 0), (6, 1)):
        print("x,y", xy, "powers of a,b,c,d", {k[2:]: v for k, v in poly.items() if k[:2] == xy})
