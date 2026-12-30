"""Degree obstruction and a constructive lattice test for torus phase locks."""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, gcd, prod

from sympy import ZZ, Matrix, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


def check(ok, message="Проверьте гармоники, радиусы и степень потенциала"):
    if not ok:
        raise ValueError(message)


def length(row):
    return sum(map(abs, row))


def array(a):
    return [list(map(int, r)) for r in a.tolist()]


def smith(a):
    """Both unimodular maps are retained so that the index and a lost phase can be verified."""
    if not a.rows:
        return a, eye(0), eye(a.cols)
    d, u, v = (
        t.to_Matrix() for t in smith_normal_decomp(DomainMatrix.from_Matrix(a).convert_to(ZZ))
    )
    check(u * a * v == d and abs(u.det()) == abs(v.det()) == 1)
    check(all(d[i, j] == 0 for i in range(d.rows) for j in range(d.cols) if i != j))
    return d, u, v


def ball(q, r):
    if q == 0:
        yield ()
        return
    for j in range(-r, r + 1):
        for row in ball(q - 1, r - abs(j)):
            yield (j, *row)


def count(q, r):
    return sum(2**k * comb(q, k) * comb(r, k) for k in range(min(q, r) + 1))


def relations(w, limit):
    """Enumerate in the free coordinates of W^T k = 0. No assumption of a unit minor."""
    m, d = w.shape
    piv = list(w.T.rref()[1])
    check(len(piv) == d)
    free = [i for i in range(m) if i not in piv]
    check(count(len(free), limit) <= 250000, "Слишком много свободных индексов")
    chart = -w[piv, :].T.inv() * w[free, :].T
    den = abs(int(w[piv, :].det()))
    nums = array(chart * den)
    check(Matrix(nums) == chart * den if free else True)
    out = []
    for v in ball(len(free), limit):
        if not any(v) or next(i for i in v if i) < 0:
            continue
        z = [sum(x * y for x, y in zip(t, v, strict=True)) for t in nums]
        if any(a % den for a in z):
            continue
        t = [0] * m
        for i, j in zip(free, v, strict=True):
            t[i] = j
        for i, j in zip(piv, z, strict=True):
            t[i] = j // den
        if length(t) > limit or gcd(*t) != 1:
            continue
        if next(k for k in t if k) < 0:
            t = [-k for k in t]
        check(w.T * Matrix(t) == zeros(d, 1))
        out.append(tuple(t))
    return sorted(out, key=lambda t: (length(t), t)), {
        "pivots": piv,
        "free": free,
        "denominator": den,
        "numerators": nums,
        "tested": count(len(free), limit),
    }


def obstruction(core, full, q):
    """A rational point annihilated by every short mode, outside the desired orbit."""
    m = full.rows
    a = Matrix(core) if core else zeros(0, m)
    d, u, v = smith(a)
    diagonal = [abs(int(d[i, i])) for i in range(min(d.shape)) if d[i, i]]
    r = len(diagonal)
    index = prod(diagonal)
    info = {
        "rank": r,
        "flat": q - r,
        "components": index,
        "diagonal": diagonal,
        "left": array(u),
        "right": array(v),
    }
    if r == q and index == 1:
        return info | {"phase": "single"}
    if r < q:
        # Any remaining free angular direction with nonzero pairing will do.
        j = next(k for k in range(r, m) if any(full.T * v[:, k]))
        dot = next(int(t) for t in full.T * v[:, j] if t)
        den = 2 * abs(dot)
        phase = "continuous"
    else:
        j = next(i for i, t in enumerate(diagonal) if t > 1)
        den = diagonal[j]
        phase = "copies"
    h = next(list(map(int, k)) for k in full.T.tolist() if int((Matrix([k]) * v[:, j])[0]) % den)
    x = [Q(int(t), den) % 1 for t in v[:, j]]
    check(any(x))
    check(all(sum(c * y for c, y in zip(k, x, strict=True)) % 1 == 0 for k in core))
    angle = sum(c * y for c, y in zip(h, x, strict=True)) % 1
    check(0 < angle < 1)
    return info | {
        "phase": phase,
        "witness": {"turns": list(map(str, x)), "long": h, "angle": str(angle)},
    }


@lru_cache(maxsize=512)
def classify(waves, degree):
    """Stop at the first even degree with a saturated rank m-d lattice of short relations."""
    w = Matrix(waves)
    m, d = w.shape
    q = m - d
    check(q >= 0)
    rels, chart = relations(w, degree)
    diag, left, right = smith(w.T)
    check(all(diag[i, i] for i in range(d)))
    full = right[:, d:]
    check(w.T * full == zeros(d, q))
    shape = {
        "frequencies": array(w),
        "kernel": array(full.T),
        "source_left": array(left),
        "source_right": array(right),
        "source_diagonal": [int(diag[i, i]) for i in range(d)],
        "chart": chart,
        "relations": [list(t) for t in rels],
    }
    basis = zeros(m, 0)
    core = []
    steps = []
    pos = 0
    least = local = None
    for limit in range(2, degree + 1, 2):
        while pos < len(rels) and length(rels[pos]) <= limit:
            row = rels[pos]
            new = hermite_normal_form(basis.row_join(Matrix(row)))
            if basis != new:
                basis = new
                core.append(row)
            pos += 1
        check(basis == hermite_normal_form(Matrix(rels[:pos]).T) if pos else not core)
        result = obstruction(core, full, q)
        if "witness" in result:
            x = list(map(Q, result["witness"]["turns"]))
            check(all(sum(c * y for c, y in zip(k, x, strict=True)) % 1 == 0 for k in rels[:pos]))
        steps.append(result | {"degree": limit, "count": pos, "retained": len(core)})
        if limit >= 4 and result["rank"] == q and local is None:
            local = limit
        if limit >= 4 and result["phase"] == "single":
            least = limit
            break
    return shape | {
        "degree": least,
        "local_degree": local,
        "steps": steps,
        "locks": [list(row) for row in core],
    }
