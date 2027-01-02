"""Emit a statement about the original rational functions and their derivatives."""

import sympy as sp

from . import separate
from .prolong_lean import formula
from .separate_map import compile_map, poly

LEMMAS = ("Cross.Separate.criterion",)


class Emit:
    def __init__(self, c):
        self.c = c
        self.vars = c.axes + c.params
        params = [f"k{i}" for i in range(len(c.params))]
        self.names = ["z", "t", *params]
        self.weights = [f"w{i}" for i in range(len(c.terms))] if len(c.terms) > 1 else []
        self.attrs = ["(D E : Op K)", f"({' '.join(self.names + self.weights)} : K)"]
        self.proof = []
        zeros = []
        for x in params + self.weights:
            for d in ("D", "E"):
                name = d + x
                self.attrs.append(f"({name} : {d} {x}=0)")
                zeros.append(name)
        self.rewrite = ", ".join(
            [
                "dprod",
                "map_add",
                "map_sub",
                "map_neg",
                "dn",
                "map_zero",
                "Derivation.map_one_eq_zero",
                "Derivation.leibniz_div",
                "smul_eq_mul",
                "zero_mul",
                "mul_zero",
                "neg_zero",
                "zero_add",
                "add_zero",
                "sub_zero",
                *zeros,
            ]
        )
        self.positive = {}
        self.grads = {}
        for guard in c.guards:
            self.nonzero(guard)

    def f(self, x):
        return formula(x, self.vars, self.names, True)

    def nonzero(self, x):
        if x in self.positive:
            return self.positive[x]
        k = "nz" + str(len(self.positive))
        s = f"{self.f(x)} ≠ 0"
        if x.is_number:
            self.proof.append(f"have {k} : {s} := by norm_num")
        else:
            self.attrs.append(f"({k} : {s})")
        self.positive[x] = k
        return k

    def quotient(self, r):
        return f"({self.f(r.num)} / {self.f(r.den)})"

    def grad(self, f):
        if f in self.grads:
            return self.grads[f]
        n = "h" + str(len(self.grads))
        self.grads[f] = n
        a, b = [self.f(poly(f.diff(x))) for x in self.c.axes]
        if f.is_Integer:
            self.proof.extend(
                [
                    f"have {n} : Gradient D E z t {self.f(f)} {a} {b} := by",
                    f"  constructor <;> simp only [{self.rewrite}]",
                ]
            )
            return n
        self.proof.extend(
            [
                f"have {n} : Gradient D E z t {self.f(f)} {a} {b} := by",
                "  constructor <;> apply sub_eq_zero.mp <;>",
                f"    simp (config := {{failIfUnchanged := false}}) only [{self.rewrite}] <;> ring",
            ]
        )
        return n

    def motion(self, r, n, guard=None):
        g = self.grad(r.num)
        h = self.grad(r.den)
        v = guard or self.nonzero(r.den)
        self.proof.append(
            f"have {n} := {g}.div {h} {v} (A:={self.f(r.a)}) (B:={self.f(r.b)}) (by ring) (by ring)"
        )

    def profiles(self):
        self.motion(self.c.p, "pa")
        self.motion(self.c.q, "pb")
        self.attrs.append(
            f"(profile : Normal D E {self.quotient(self.c.p)} {self.quotient(self.c.q)})"
        )
        self.proof.append("have chart := profile.chart pa pb")

    def term(self, term, i):
        r = term.expr
        self.motion(r, f"f{i}")
        if term.mode == "logarithmic":
            n = self.nonzero(r.num)
            d = self.nonzero(r.den)
            mode = f"(div_ne_zero {n} {d})"
            den = "(by ring)" if r.den == 1 else f"(by field_simp [{d}]; ring)"
        else:
            mode = "(one_ne_zero : (1:K) ≠ 0)"
            den = "(by ring)"
        u = term.slope
        self.proof.append(
            f"obtain ⟨l{i},hval{i}⟩ := chart.slope f{i} {mode} "
            + f"(g:={self.f(u.scale)}) (N:={self.f(u.num)}) (L:={self.f(u.den)}) (by ring) {den}"
        )
        self.motion(term.derivative, f"mt{i}", f"l{i}")
        v = term.response
        self.proof.append(
            f"have r{i} := chart.response mt{i} hval{i} "
            + f"(g:={self.f(v.scale)}) (N:={self.f(v.num)}) (L:={self.f(v.den)}) (by ring) (by ring)"
        )
        mult = poly(sp.cancel(self.c.denominator / v.den))
        self.proof.append(
            f"have wgt{i} := r{i}.clear (g:={self.f(mult)}) (M:={self.f(self.c.denominator)}) "
            + f"(R:={self.f(self.c.columns[i])}) (by ring) (by ring)"
        )
        if self.weights:
            self.proof.append(f"have t{i} := times wgt{i} Ew{i}")
        e = self.quotient(r)
        return f"(D {e} / " + (e if term.mode == "logarithmic" else "(1:K)") + ")"

    def mix(self, values):
        if not self.weights:
            return values[0]
        return (
            "(" + " + ".join(f"{k} * {v}" for k, v in zip(self.weights, values, strict=True)) + ")"
        )

    def combine(self):
        if not self.weights:
            return "wgt0", "r0.nz"
        d = self.c.denominator
        product = self.c.terms[0].response.den
        checked = "r0.nz"
        current = "t0"
        for i, term in enumerate(self.c.terms[1:], 1):
            checked = f"(mul_ne_zero {checked} r{i}.nz)"
            product = poly(product * term.response.den)
            self.proof.append(f"have m{i} := plus {current} t{i} rfl")
            current = f"m{i}"
        quotient = self.f(poly(sp.cancel(product / d)))
        self.proof.append(f"have bot : {self.f(d)} ≠ 0 := by")
        self.proof.append(f"  have s := {checked}")
        expr = " * ".join(self.f(t.response.den) for t in self.c.terms)
        self.proof.append(f"  rw [show {expr}={self.f(d)}*{quotient} by ring] at s")
        self.proof.append("  exact (mul_ne_zero_iff.mp s).1")
        return current, "bot"

    def table(self):
        top = max((i for i, _ in self.c.rows), default=-1)
        parts = []
        cond = []
        for i in range(top + 1):
            size = max((b for a, b in self.c.rows if a == i), default=-1)
            items = []
            for j in range(size + 1):
                if (i, j) in self.c.rows:
                    value = self.mix(list(map(self.f, self.c.rows[i, j])))
                    cond.append(value + "=0")
                    items.append(value)
                else:
                    items.append("(0 : K)")
            parts.append("[" + ", ".join(items) + "]")
        coeffs = "[" + ", ".join(parts) + "]"
        pf, d = self.combine()
        ident = (
            "(by change _ = (0:K); ring)"
            if not cond
            else "(by simp only [tab,grid,List.map_cons,List.map_nil,val]; ring)"
        )
        self.proof.extend(
            [
                f"let tab : List (List K) := {coeffs}",
                "have flat : still D E tab := by",
                f"  simp [tab, still, frozen, {self.rewrite}]",
                f"have answer := chart.check {d} {pf} tab {ident} flat",
                "simpa [tab, and_assoc] using answer",
            ]
        )
        return " ∧\n      ".join(cond) if cond else "True"

    def source(self):
        self.profiles()
        if not self.c.jac:
            goal = "False"
            self.proof.append("exact chart.jac (by ring)")
        else:
            values = [self.term(t, i) for i, t in enumerate(self.c.terms)]
            rhs = self.table()
            goal = "E " + self.mix(values) + " = 0 ↔\n      " + rhs
        return (
            "import PhysicsCAS.Separate\nimport Mathlib.Tactic.Ring\n"
            "import Mathlib.Tactic.FieldSimp\n\nset_option autoImplicit false\n"
            "set_option maxHeartbeats 12000000\nset_option maxRecDepth 8192\n"
            "set_option linter.unusedSimpArgs false\nnamespace Generated\nopen Cross Cross.Separate\n\n"
            "theorem constraints {K : Type} [Field K] [CharZero K]\n    "
            + "\n    ".join(self.attrs)
            + " :\n    "
            + goal
            + " := by\n  "
            + "\n  ".join(self.proof)
            + "\n\nend Generated\n\n#print axioms Generated.constraints\n"
            + "".join(f"#print axioms {k}\n" for k in LEMMAS)
        )


def certificate(row):
    separate.audit(row)
    return Emit(compile_map(row["input"])).source()
