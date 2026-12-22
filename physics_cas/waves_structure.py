"""Invariants under constant field redefinitions and polynomial quadratic actions."""

from fractions import Fraction as Q
from itertools import combinations

import sympy as sp

from .drive_models import check, encode, matrix
from .enclose_family import Band
from .waves_models import labels

q = sp.Symbol("q")


def simultaneous(left, right):
    """Solve A_i T = T B_i, including the invertibility constraint."""
    n = left[0].rows
    variables = sp.symbols(f"u:{n * n}")
    T = sp.Matrix(n, n, variables)
    eqs = [v for a, b in zip(left, right, strict=True) for v in a * T - T * b]
    basis = sp.linear_eq_to_matrix(eqs, variables)[0].nullspace()
    if not basis:
        return None
    params = variables[: len(basis)]
    X = sum((t * v.reshape(n, n) for t, v in zip(params, basis, strict=True)), sp.zeros(n))
    det = X.det(method="berkowitz").expand()
    if not det:
        return None
    # Degree in each parameter is at most n. Preserve a nonzero polynomial.
    for t in params:
        for i in range(n + 1):
            if value := det.subs(t, i).expand():
                X = X.subs(t, i)
                det = value
                break
    check(X.det() != 0 and all(a * X == X * b for a, b in zip(left, right, strict=True)))
    return encode(X)


def symmetrizers(K, degree):
    n = K.rows
    terms = []
    for j in range(degree + 1):
        for a in range(n):
            for b in range(a, n):
                U = sp.zeros(n)
                U[a, b] = U[b, a] = q**j
                terms.append(U)
    cols = []
    for U in terms:
        D = U * K - K.T * U
        cols.append(
            [
                D[i, j].expand().coeff(q, d)
                for i, j in combinations(range(n), 2)
                for d in range(degree + 5)
            ]
        )
    A = sp.Matrix(cols).T if n > 1 else sp.zeros(0, len(cols))
    return [sum((v * U for v, U in zip(z, terms, strict=True)), sp.zeros(n)) for z in A.nullspace()]


def candidates(basis, n):
    for U in basis:
        yield U
        yield -U
    if basis:
        yield sum(basis, sp.zeros(n))
    if n == 2:
        for U, V in combinations(basis, 2):
            for power in range(9):
                for k in sorted({sp.Integer(2) ** power, sp.Integer(2) ** (-power)}):
                    for sign in (1, -1):
                        yield U + sign * k * V
                        yield -U + sign * k * V


def find_action(K):
    """Sufficient positivity test on q>0. Absence of a witness is inconclusive."""
    n = K.rows
    trials = []
    for degree in range(3):
        basis = symmetrizers(K, degree)
        trial = {"degree": degree, "dimension": len(basis)}
        trials.append(trial)
        if not degree:
            trial["forced_zero_diagonal"] = [
                i for i in range(n) if all(U[i, i] == 0 for U in basis)
            ]
            X = sum(
                (v * U for v, U in zip(sp.symbols(f"u:{len(basis)}"), basis, strict=True)),
                sp.zeros(n),
            )
            trial["all_singular"] = X.det(method="berkowitz").expand() == 0
            if trial["all_singular"]:
                continue
        for M in candidates(basis, n):
            minors = []
            for j in range(1, n + 1):
                d = M[:j, :j].det(method="berkowitz").expand()
                if not d or any(v < 0 for v in sp.Poly(d, q).all_coeffs()):
                    break
                minors.append(str(d))
            if len(minors) == n:
                S = (M * K).expand()
                check(M == M.T and S == S.T)
                return {"trials": trials, "minors": minors}, M, S
    return {"trials": trials}, None, None


def action(K):
    report, M, S = find_action(K)
    if M is not None:
        report.update(mass=encode(M), stiffness=encode(S))
    return report


def symbol(matrices, terms):
    return sum(
        (A * q**m for A, (m, h) in zip(matrices, terms, strict=True) if h == 0),
        sp.zeros(matrices[0].rows),
    )


def analyze(p, fit, refs):
    n = p.size
    matrices = [sp.Matrix(fit.point)[:, j : j + n] for j in range(0, p.width, n)]
    K = symbol(matrices, p.terms)
    result = {
        "matrices": list(map(encode, matrices)),
        "continuum": encode(K),
        "characteristic": str(K.charpoly("z").as_expr()),
        "action": action(K),
    }
    # Intervals here and below are unconditional on sparsity or calibration.
    boxes = []
    traces = []
    zero = Band(Q(0), Q(0))
    for t in range(len(matrices)):
        block = fit.ranges[n * t : n * (t + 1)]
        if None in block:
            boxes.append(None)
            traces.append(None)
        else:
            box = [[Band.parse(block[j][i]) for j in range(n)] for i in range(n)]
            boxes.append(box)
            traces.append(sum((box[i][i] for i in range(n)), zero))
    result["traces"] = [b.show() if b else None for b in traces]
    cuts = []
    for a, b in combinations(range(len(boxes)), 2):
        A, B = boxes[a], boxes[b]
        if A is None or B is None:
            continue
        for i in range(n):
            for j in range(n):
                c = sum((A[i][k] * B[k][j] - B[i][k] * A[k][j] for k in range(n)), zero)
                if not c.contains(0):
                    cuts.append({"terms": [a, b], "entry": [i, j], "band": c.show()})
    result["noncommuting"] = cuts
    result["references"] = {}
    for name in labels(refs):
        raw = refs[name]
        check(isinstance(raw, list) and len(raw) == len(matrices))
        other = [matrix(v, n, n) for v in raw]
        result["references"][name] = {
            "representative_map": simultaneous(matrices, other),
            "excluded_by_trace": [
                i for i, v in enumerate(traces) if v and not v.contains(Q(other[i].trace()))
            ],
        }
    return result
