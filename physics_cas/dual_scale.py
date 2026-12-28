"""Fraction-free minimax regression with few parameters and many inequalities."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import gcd, lcm


def check(ok, msg="Не удалось подтвердить масштаб погрешности"):
    if not ok:
        raise ValueError(msg)


@dataclass(frozen=True)
class Fit:
    scale: Q
    free: tuple
    weights: tuple
    prices: dict


def integers(row):
    unit = lcm(*(v.denominator for v in row))
    check(unit.bit_length() <= 4096, "Слишком длинные знаменатели")
    v = [int(x * unit) for x in row]
    k = gcd(unit, *v)
    return unit // k, tuple(x // k for x in v)


def master(columns, free, limit=2048):
    """Maximize y·p for p >= 0, Bp=0, Cp<=0, w·p<=1.

    Columns are integers (B, C, w, y). A zero weight is allowed for
    constraints satisfied at the origin (y ≤ 0), so the gain is still
    bounded by max(0, max y/w for w > 0). The small dual basis
    makes a fraction-free tableau useful even with hundreds of observations.
    The returned certificate is checked directly in both directions.
    """
    n = len(columns)
    check(n and 0 <= free <= len(columns[0]) - 2)
    check(
        all(len(c) == len(columns[0]) and (c[-2] > 0 or c[-2] == 0 and c[-1] <= 0) for c in columns)
    )
    rows = [list(v) for v in zip(*columns, strict=True)]
    gain = rows.pop()
    rows = [*rows[:free], *([-v for v in r] for r in rows[:free]), *rows[free:]]
    m = len(rows)
    for i, r in enumerate(rows):
        r.extend(int(i == j) for j in range(m))
        r.append(int(i == m - 1))
    gain += [0] * (m + 1)
    basis = list(range(n, n + m))
    den = 1
    for step in range(limit):
        if step < 3 * m + 8:
            entering = max(range(n + m), key=gain.__getitem__)
            if gain[entering] <= 0:
                break
        else:
            # Bland's tie breaking if progress degenerates.
            entering = next((j for j in range(n + m) if gain[j] > 0), None)
            if entering is None:
                break
        best = None
        for i, r in enumerate(rows):
            if r[entering] <= 0:
                continue
            if best is None:
                best = i
                continue
            t = rows[best]
            d = r[-1] * t[entering] - t[-1] * r[entering]
            if d < 0 or (not d and basis[i] < basis[best]):
                best = i
        check(best is not None)
        pivot = rows[best]
        num = pivot[entering]
        # The previous pivot divides every updated entry (determinant
        # identity). Certifying the final tableau does not rely on this.
        for r in (*rows, gain):
            if r is pivot:
                continue
            a = r[entering]
            if a:
                r[:] = [(num * b - a * c) // den for b, c in zip(r, pivot, strict=True)]
            elif num != den:
                r[:] = [num * b // den for b in r]
        den = num
        basis[best] = entering
    else:
        raise ValueError("Слишком много шагов симплекс-метода")
    p = {i: r[-1] for i, r in zip(basis, rows, strict=True) if i < n and r[-1]}
    x = [-v for v in gain[n:-1]]
    z = [a - b for a, b in zip(x[:free], x[free : 2 * free], strict=True)] + x[2 * free :]
    check(min(x) >= 0 and min(p.values(), default=0) >= 0)
    check(all(sum(a * b for a, b in zip(c[:-1], z, strict=True)) >= den * c[-1] for c in columns))
    totals = [sum(a * columns[i][j] for i, a in p.items()) for j in range(len(z) + 1)]
    check(not any(totals[:free]) and all(v <= 0 for v in totals[free:-2]))
    check(totals[-2] <= den and totals[-1] == z[-1])
    return den, z, p


def minimize(rows, free, *, domain=()):
    """Minimize k>=0 such that B_i b + C_i x + w_i k >= y_i, x >= 0.

    Rows are (B_i, C_i, w_i, y_i). The pairs of signed inequalities need
    not be exact negatives, for instance when a timing error is allowed.
    Optional pairs (C, y) add hard inequalities C·x ≥ y with y ≤ 0.
    """
    check(rows and all(len(b) == free and w > 0 for b, c, w, y in rows))
    if domain:
        check(all(y <= 0 and len(c) == len(rows[0][1]) for c, y in domain))
        rows = [*rows, *(((0,) * free, c, 0, y) for c, y in domain)]
    units, columns = zip(*(integers((*b, *c, w, y)) for b, c, w, y in rows), strict=True)
    den, z, p = master(columns, free)
    return Fit(
        Q(z[-1], den),
        tuple(Q(v, den) for v in z[:free]),
        tuple(Q(v, den) for v in z[free:-1]),
        {i: Q(v * units[i], den) for i, v in p.items()},
    )
