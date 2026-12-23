"""Split a dyon into independent profiles and synthesize background-preserving interactions."""

from dataclasses import dataclass

import sympy as sp

from .causality_symbol import System, check, pairing, strings
from .uplift_system import encode, number


def below(limit):
    """Largest dyadic power 2^-j, j nonnegative, strictly below the rational limit."""
    check(limit > 0)
    val = sp.S.One
    while val >= limit:
        val /= 2
    return val


@dataclass(frozen=True)
class Split:
    m: int
    A: sp.Rational
    U: sp.Rational
    d: sp.Rational
    a: sp.Rational
    k: sp.Rational
    low: sp.Rational
    high: sp.Rational
    profiles: tuple
    base: sp.Rational
    coupling: sp.Rational

    @property
    def G(self):
        return (self.base * sp.eye(self.m) + self.coupling * sp.ones(self.m)) / self.m

    def cap(self, t):
        return tuple(self.U * t / (c + t) ** 2 for c in self.profiles)

    @property
    def bounds(self):
        # Rank-one updates of two diagonal matrices. A_i>high so the cap is increasing.
        return -self.base / self.m, 1 / sum(1 / (v - self.base) for v in self.cap(self.low))

    def action(self):
        """Dimensionless density as an expression, not restricted to the background."""
        X = sp.Matrix(sp.symbols(f"X1:{self.m + 1}"))
        B = sp.Matrix(sp.symbols(f"B1:{self.m + 1}"))
        P = sp.Matrix([b * x - c * b * b + 1 for x, b, c in zip(X, B, self.profiles, strict=True)])
        L = (X.dot(B) - self.U * B.dot(B) / 2) / self.m - 1 + pairing(P, self.G) / 2
        return X, B, L

    def response(self, t):
        """Full Hessian in physical components. The scale u cancels at the chosen point."""
        m = self.m
        H = sp.zeros(10 * m)
        W = self.d**2 * self.G / t
        R = sp.diag(*(c + t for c in self.profiles))
        J = self.U * sp.eye(m) / m - R * self.G * R / t
        V = self.d * (sp.eye(m) / m - self.G * R / t)
        for i, c in enumerate(self.profiles):
            e = (c - t) / self.d
            D = self.d / m
            h = (self.U - c + t) / m
            perm = (D * e + h) / (1 + e**2)
            theta = (D - e * h) / (1 + e**2)
            f = 4 * i
            b = 4 * m + 6 * i
            # E_1=-F_01, E_2=-F_02, E_3=-F_03, E_4=-F_04 for every species.
            for j in range(m):
                H[f, 4 * j] = W[i, j]
                H[b + 3, 4 * m + 6 * j + 3] = -J[i, j]
                H[f, 4 * m + 6 * j + 3] = H[4 * m + 6 * j + 3, f] = V[i, j]
            H[f + 1, f + 1] = H[f + 2, f + 2] = perm
            H[f + 3, f + 3] = D / e
            H[b, b] = H[b + 1, b + 1] = -perm
            H[b + 2, b + 2] = -D / e
            H[b + 4, b + 4] = H[b + 5, b + 5] = -h
            H[f + 1, b + 1] = H[b + 1, f + 1] = -theta
            H[f + 2, b] = H[b, f + 2] = theta
        return System(4, tuple("abcd"[:m]), H)

    def record(self, t):
        m = self.m
        X, B, L = self.action()
        s = sp.Symbol("s")
        at = {b: s for b in B} | {x: c * s - 1 / s for x, c in zip(X, self.profiles, strict=True)}
        check(sp.cancel(L.subs(at) - (self.A - self.U / 2) * s**2 + 2) == 0)
        gamma = -self.a * self.d / (2 * m)
        for x, b, c in zip(X, B, self.profiles, strict=True):
            D = self.d * L.diff(x).subs(at)
            H = -L.diff(b).subs(at)
            check(sp.cancel(D - self.d * s / m) == 0)
            check(sp.cancel(H - ((self.U - c) * s + 1 / s) / m) == 0)
            check(sp.cancel(self.a * s * H - self.k * s * D - 2 * gamma * at[x] * s / self.d) == 0)
        p = (self.A + t) ** 2 / (self.U * (self.A - t))
        lo, hi = self.bounds
        check(lo < self.coupling < hi)
        return {
            "fields": m,
            "profiles": strings(self.profiles),
            "density": str(L),
            "d": str(self.d),
            "diagonal_chern": str(gamma),
            "G": encode(self.G.tolist()),
            "base": str(self.base),
            "coupling": str(self.coupling),
            "coupling_window": strings((lo, hi)),
            "cap": strings(self.cap(self.low)),
            "A": str(self.A),
            "U": str(self.U),
            "t": str(t),
            "t_range": strings((self.low, self.high)),
            "fastest_squared_at_least": str(p),
        }


def synthesize(parent, raw):
    check(
        "actions" in parent
        and isinstance(raw, dict)
        and {"fields", "action"} <= set(raw) <= {"fields", "action", "coupling"}
    )
    m = raw["fields"]
    action = raw["action"]
    check(
        type(m) is int
        and 2 <= m <= 4
        and type(action) is int
        and 0 <= action < len(parent["actions"])
    )
    A, U, d, a, k = [sp.Rational(parent["parameters"][key]) for key in ("A", "U", "d", "a", "k")]
    low, high = map(sp.Rational, parent["interval"]["t_bounds"])
    t = sp.Rational(parent["interval"]["t"])
    rho = sp.Rational(parent["actions"][action]["rho"])
    delta = below(min(A - high, U - A + low) / (m - 1))
    while True:
        profiles = tuple(A + (2 * i - m + 1) * delta for i in range(m))
        cap = [U * low / (c + low) ** 2 for c in profiles]
        if min(cap) > rho:
            break
        delta /= 2
    bound = 1 / sum(1 / (v - rho) for v in cap)
    coupling = number(raw["coupling"]) if "coupling" in raw else below(bound / 2)
    check(
        -rho / m < coupling < bound,
        "Связь вне интервала строгой положительности на заданном отрезке",
    )
    result = Split(m, A, U, d, a, k, low, high, profiles, rho, coupling)
    return result, t
