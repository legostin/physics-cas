"""Sparse, degree-limited polynomial membership with exact multipliers.

The incidence graph is bipartite. Vertices on one side are monomials.
The opposite side contains monomial multiples of the equations. Visit
only components touching a question. Unvisited rows have disjoint support
and cannot help represent any of the proposed combinations.
"""

from collections import deque
from fractions import Fraction as Q

from .copy_algebra import check


def shift(a, b):
    return tuple(i + j for i, j in zip(a, b, strict=True))


def quotient(a, b):
    c = []
    for i, j in zip(a, b, strict=True):
        if i < j:
            return None
        c.append(i - j)
    return tuple(c)


def add(target, row, scale):
    for i, v in row.items():
        w = target.get(i, 0) + v * scale
        if w:
            target[i] = w
        elif i in target:
            del target[i]


def times(row, k):
    return {i: v * k for i, v in row.items()}


def insert(table, row, track):
    """Insert a normalized sparse row or return the dependence certificate."""
    while row:
        i = max(row)
        if i not in table:
            v = 1 / row[i]
            table[i] = times(row, v), times(track, v)
            return None
        values, history = table[i]
        k = -row[i]
        add(row, values, k)
        add(track, history, k)
    return track


def search(equations, candidates, degree, size):
    """Compute linear laws in the chosen target list and multiplier budget."""
    active = sorted({m for f in candidates for m in f})
    queue, seen = deque(active), set(active)
    pivots, visited = {}, set()
    terms = [
        (i, m, degree - max(map(sum, row))) for i, row in enumerate(equations) for m in sorted(row)
    ]
    while queue:
        a = queue.popleft()
        for i, b, budget in terms:
            k = quotient(a, b)
            if k is None or sum(k) > budget or (i, k) in visited:
                continue
            visited.add((i, k))
            check(len(visited) <= 100000, "Превышен размер матрицы поиска. Снизьте степень")
            row = {shift(t, k): v for t, v in equations[i].items()}
            for m in sorted(row):
                if m not in seen:
                    seen.add(m)
                    queue.append(m)
            insert(pivots, row, {(i, k): Q(1)})
    rank = len(pivots)
    zero = (0,) * size
    answers = []
    for i, row in enumerate(candidates):
        hist = insert(pivots, row.copy(), {(-1 - i, zero): Q(1)})
        if hist is None:
            continue
        weights = [hist.get((-1 - j, zero), Q(0)) for j in range(len(candidates))]
        multipliers = [
            [index, [[i, n] for i, n in enumerate(k) if n], str(-v)]
            for (index, k), v in sorted(hist.items())
            if index >= 0
        ]
        answers.append({"weights": list(map(str, weights)), "multipliers": multipliers})
        if i == 0:  # Candidate zero is the constant 1. A contradiction suffices.
            break
    return {
        "monomials": len(seen),
        "rows": len(visited),
        "equation_rank": rank,
        "laws": answers,
    }
