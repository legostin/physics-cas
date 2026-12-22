"""Specialize the general four-reading result and prove rounded bounds in Lean."""

from dataclasses import dataclass
from math import factorial

import sympy as sp

from .synthesis_lean import Proof, _real
from .validated import Unresolved

DEN = 10**14
CHECK = " (by norm_num)"


@dataclass(frozen=True)
class Box:
    lo: sp.Rational
    hi: sp.Rational
    name: str


def exact(x):
    return Box(x, x, f"(Box.exactVal {_real(x)})")


class Calculation:
    """Emit a second calculation, independent of the 128-bit search intervals."""

    def __init__(self):
        self.lines = []

    def step(self, rule, lo, hi, args, checks=2):
        lo = sp.floor(lo * DEN) / DEN
        hi = sp.ceiling(hi * DEN) / DEN
        name = f"b{len(self.lines)}"
        self.lines.append(
            f"have {name} := Box.{rule} (l:={_real(lo)}) (u:={_real(hi)}) {args}" + CHECK * checks
        )
        return Box(lo, hi, name)

    def exp(self, expr, x):
        if abs(x) > 32:
            raise Unresolved()
        # Taylor up to degree 15 after scaling to |x| ≤ 1/2.
        y = x
        while abs(y) > sp.S.Half:
            y /= 2
        p = sum(y**i / factorial(i) for i in range(16))
        err = abs(y) ** 16 * 17 / (factorial(16) * 16)
        lo = sp.floor((p - err) * DEN) / DEN
        hi = sp.ceiling((p + err) * DEN) / DEN
        name = f"b{len(self.lines)}"
        self.lines.append(f"""have {name} : Box (Real.exp {_real(y)}) {_real(lo)} {_real(hi)} := by
    have h := abs_le.mp (Real.exp_bound (x:={_real(y)}) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]""")
        box = Box(lo, hi, name)
        while y != x:
            y *= 2
            box = self.step("double", box.lo**2, box.hi**2, f"(y:={_real(y)}) {box.name}", 4)
        name = f"b{len(self.lines)}"
        self.lines.append(
            f"have {name} : Box (Real.exp ({expr})) {_real(box.lo)} {_real(box.hi)} := by\n"
            f"    rw [show {expr} = {_real(x)} by norm_num]\n    exact {box.name}"
        )
        return Box(box.lo, box.hi, name)

    def add(self, x, y):
        return self.step("add", x.lo + y.lo, x.hi + y.hi, f"{x.name} {y.name}")

    def sub(self, x, y):
        return self.step("sub", x.lo - y.hi, x.hi - y.lo, f"{x.name} {y.name}")

    def mul(self, x, y):
        if min(x.lo, y.lo) < 0:
            raise Unresolved()
        return self.step("mul", x.lo * y.lo, x.hi * y.hi, f"{x.name} {y.name}", 4)

    def div(self, x, y):
        if x.lo < 0 or y.lo <= 0:
            raise Unresolved()
        return self.step("div", x.lo / y.hi, x.hi / y.lo, f"{x.name} {y.name}", 4)

    def times(self, x, y):
        lo, hi = sorted((x.lo * y, x.hi * y))
        return self.step("times", lo, hi, f"{x.name} {_real(y)}")

    def term(self, x, y, e):
        if x.lo >= 0:
            absolute = Box(x.lo, x.hi, f"(Box.absPos {x.name} (by norm_num))")
        elif x.hi <= 0:
            absolute = self.step("absNeg", -x.hi, -x.lo, x.name, 3)
        else:
            raise Unresolved()
        return self.add(self.times(x, y), self.times(absolute, e))

    def compute(self, M, rows):
        _, b, c, d = [r - rows[0][0] for r, _, _ in rows]
        drops = {}

        def drop(t, m):
            if (t, m) not in drops:
                decay = self.exp(f"-{_real(t)} * {_real(m)}", -t * m)
                drops[t, m] = self.sub(exact(1), decay)
            return drops[t, m]

        def k(t):
            growth = self.exp(f"({_real(d)} - {_real(t)}) * {_real(M)}", (d - t) * M)
            return self.sub(
                self.mul(self.mul(exact(t), growth), drop(d, M)),
                self.mul(exact(d), drop(t, M)),
            )

        scale = self.div(k(b), k(c))

        def response(m):
            return self.sub(
                self.div(drop(b, m), drop(d, m)),
                self.mul(scale, self.div(drop(c, m), drop(d, m))),
            )

        base = response(M)
        coeff = [self.sub(self.sub(exact(1), scale), base), exact(-1), scale, base]
        terms = [self.term(x, y, e) for x, (_, y, e) in zip(coeff, rows, strict=True)]
        upper = self.add(self.add(self.add(terms[0], terms[1]), terms[2]), terms[3])
        return upper, lambda m: self.sub(response(m), base)


class LayerProof(Proof):
    def finish(self):
        return (
            super()
            .finish()
            .replace("import PhysicsCAS\n", "import PhysicsCAS.Layered\nopen Layered\n")
            .replace("maxHeartbeats 2500000", "maxHeartbeats 12000000", 1)
        )

    def bound(self, M, low, high, rows):
        return self._proof(M, rows, (low, high))

    def reject(self, M, rows):
        return self._proof(M, rows, None)

    def _proof(self, M, rows, edges):
        distances = [_real(r - rows[0][0]) for r, _, _ in rows]
        b, c, d = distances[1:]
        params = f"{_real(M)} {b} {c} {d}"
        samples = " ".join(_real(r[j]) for j in (1, 2) for r in rows)
        readings = "\n  ".join(
            f"|Layered.readAt s m w v o {_real(M)} {t} - {_real(y)}| ≤ {_real(e)} →"
            for t, (_, y, e) in zip(distances, rows, strict=True)
        )
        goals = """∀ (s : Finset ℕ) (m w : ℕ → ℝ) (v o : ℝ),
  (∀ i ∈ s, 0 < m i) → (∀ i ∈ s, 0 ≤ w i) →"""
        intro = "intro s m w v o hm hw"
        args = f"(M:={_real(M)}) (b:={b}) (c:={c}) (d:={d}) s m w v o\n   " + CHECK * 4 + " hm hw"
        budget = f"Layered.budget {params} {samples}"
        if edges:
            l, u = map(_real, edges)
            goals += f"""
  ∀ p : Finset ℕ, p ⊆ s → (∀ i ∈ p, m i ≤ {l} ∨ {u} ≤ m i) →"""
            intro += " p sub off"
            args += f" p sub {l} {u}" + CHECK * 3 + " off"
            target = f"(∑ i ∈ p, w i * Layered.dropAt {d} (m i))"
            rhs = f"{budget} / min (Layered.gap {params} {l}) (Layered.gap {params} {u})"
            conclusion = f"{target} ≤ {rhs}"
            lemma = "finite_errors"
        else:
            conclusion = f"0 ≤ {budget}"
            lemma = "compatible"
        steps = f"""{intro} h0 h1 h2 h3
  have h := Layered.{lemma} {args}
    {samples} h0 h1 h2 h3"""
        info = {"kind": "EXACT_EXPRESSION"}
        # Fall back to the symbolic result if this independent, shorter Taylor
        # expansion cannot separate zero or justify the numerical comparison.
        try:
            calc = Calculation()
            upper, gap = calc.compute(M, rows)
            if edges:
                left, right = map(gap, edges)
                z = min(left.lo, right.lo)
                if z <= 0 or upper.hi < 0:
                    raise Unresolved()
                bound = sp.ceiling(upper.hi / z * 10**5) / 10**5
                conclusion = f"{target} ≤ {_real(bound)}"
                final = f"exact h.trans (Box.quotient (r:={_real(bound)}) {upper.name} {left.name} {right.name}{CHECK * 5})"
                info.update(kind="NUMERIC", upper_drop_mPa=str(bound))
            else:
                if upper.hi >= 0:
                    raise Unresolved()
                conclusion = "False"
                final = f"exact (Box.negative {upper.name} (by norm_num)).not_ge h"
                info.update(kind="CONTRADICTION")
            steps += "\n  " + "\n  ".join([*calc.lines, final])
        except Unresolved:
            steps += "\n  exact h"
        self.claim(f"{goals}\n  {readings}\n  {conclusion}", steps)
        return {**info, "name": self.claims[-1]}
