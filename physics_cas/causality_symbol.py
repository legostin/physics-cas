"""Exact characteristics of several Abelian fields with electric and magnetic mixing."""

from dataclasses import dataclass
from functools import cached_property
from itertools import combinations, pairwise

import sympy as sp

v = sp.Symbol("v")


def check(ok, message="Проверьте входные данные causality"):
    if not ok:
        raise ValueError(message)


def strings(row):
    return list(map(str, row))


def entries(mat):
    return {f"{i},{j}": str(val) for (i, j), val in sorted(mat.todok().items()) if i <= j}


def pairing(x, M):
    return (x.T * M * x)[0]


def negative(M):
    """Congruence over Q. Return an explicit negative vector, including zero pivots."""
    check(M == M.T)
    B = sp.eye(M.rows)
    while B.cols:
        A = B.T * M * B
        p = A[0, 0]
        if p < 0:
            return B[:, 0]
        if p == 0:
            for i in range(1, B.cols):
                if A[0, i]:
                    x = B[:, i] - (A[i, i] + 1) / (2 * A[0, i]) * B[:, 0]
                    check(pairing(x, M) == -1)
                    return x
            B = B[:, 1:]
        else:
            B = B[:, 1:] - B[:, 0] * A[0, 1:] / p
    return None


def inertia(M):
    """For a real symmetric matrix characteristic roots are real, so Descartes is exact."""
    coeff = [c for c in M.charpoly().all_coeffs() if c]
    pos = sum(1 for a, b in pairwise(coeff) if a * b < 0)
    return {
        "positive": int(pos),
        "negative": len(coeff) - 1 - int(pos),
        "zero": M.rows - len(coeff) + 1,
    }


def names(dim, fields):
    return [k + str(i + 1) for k in fields for i in range(dim)] + [
        k + str(i + 1) + str(j + 1) for k in fields for i, j in combinations(range(dim), 2)
    ]


def curl(n):
    out = sp.zeros(len(n) * (len(n) - 1) // 2, len(n))
    for h, (i, j) in enumerate(combinations(range(len(n)), 2)):
        out[h, i] = -n[j]
        out[h, j] = n[i]
    return out


def blocks(matrix, count):
    return sp.diag(*([matrix] * count))


@dataclass(frozen=True)
class System:
    dim: int
    fields: tuple
    hessian: sp.ImmutableMatrix

    def __post_init__(self):
        M = sp.ImmutableMatrix(self.hessian)
        check(
            M.rows == len(names(self.dim, self.fields))
            and M == M.T
            and all(x.is_Rational for x in M)
        )
        object.__setattr__(self, "hessian", M)

    @property
    def m(self):
        return len(self.fields)

    @property
    def size(self):
        return self.dim * self.m

    @property
    def K(self):
        return self.hessian[: self.size, : self.size]

    @property
    def N(self):
        return self.hessian[: self.size, self.size :]

    @property
    def J(self):
        return -self.hessian[self.size :, self.size :]

    @cached_property
    def energy(self):
        return {"electric": inertia(self.K), "magnetic": inertia(self.J)}

    @property
    def kinetic(self):
        return self.energy["electric"]["positive"] == self.K.rows

    @property
    def positive(self):
        return self.kinetic and self.energy["magnetic"]["positive"] == self.J.rows

    @cached_property
    def hamiltonian(self):
        inv = self.K.inv()
        right = -inv * self.N
        return sp.ImmutableMatrix.vstack(
            inv.row_join(right), right.T.row_join(self.J - self.N.T * right)
        )

    def temporal(self, n, speed):
        """Principal matrix on spatial potentials in temporal gauge."""
        C = blocks(curl(n), self.m)
        F = self.N * C
        return speed**2 * self.K + speed * (F + F.T) - C.T * self.J * C

    def physical(self, n):
        """Solve all longitudinal Gauss constraints before taking the determinant."""
        k = sp.Matrix(n)
        check(k.dot(k) == 1 and self.kinetic)
        basis = sp.Matrix.hstack(*k.T.nullspace())
        T = blocks(basis, self.m)
        L = blocks(k, self.m)
        C = blocks(curl(n), self.m) * T
        longitudinal = L.T * self.K * L
        cross = L.T * (v * self.K * T + self.N * C)
        naive = T.T * self.temporal(n, v) * T
        removed = (cross.T * longitudinal.inv() * cross).applyfunc(sp.expand)
        pencil = (naive - removed).applyfunc(sp.expand)
        check(pencil == pencil.T)
        return pencil, removed

    def first_order(self, n):
        C = blocks(curl(n), self.m)
        D = sp.zeros(self.hessian.rows)
        D[: self.size, self.size :] = C.T
        D[self.size :, : self.size] = C
        return D * self.hamiltonian

    def spectrum(self, n, *, fast=False):
        pencil, removed = self.physical(n)
        size = self.size - self.m
        polynomial = sp.Poly(pencil.det(method="domain-ge"), v, domain=sp.QQ).monic()
        check(polynomial.degree() == 2 * size)
        # Independently evolve (D,B), including nondynamical divergence constraints.
        full = self.first_order(n).charpoly(v)
        zeros = self.hessian.rows - 2 * size
        check(sp.expand(full.as_expr() - polynomial.as_expr() * v**zeros) == 0)
        real = polynomial.intervals(eps=sp.Rational(1, 10**8), fast=fast)
        count = sum(mult for _, mult in real)
        if self.positive:
            check(count == 2 * size and polynomial.eval(0) != 0)
        return {
            "normal": strings(n),
            "polarizations": size,
            "determinant": str(sp.factor(polynomial.as_expr())),
            "nonreal": 2 * size - count,
            "real": [[str(l), str(h), i] for (l, h), i in real],
            "longitudinal_correction": bool(removed.todok()),
            "constraint_zeros": zeros,
            "at_light_cone": [inertia(pencil.subs(v, s)) for s in (1, -1)],
        }
