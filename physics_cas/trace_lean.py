"""Prove a conservation obstruction directly from the input equations."""

import sympy as sp

from .copy_algebra import check
from .prolong_lean import formula
from .trace_conditions import analyze
from .trace_projection import VALUE, parse

LEMMAS = ("Cross.Trace.criterion",)


class Emit:
    def __init__(self, q):
        self.q = q
        m = self.m = q.m
        self.syms = (m.phase, *m.hidden, VALUE)
        self.names = ["k", *(f"x{i}" for i in range(len(m.hidden)))]
        self.proof = []
        self.attrs = [
            "(D E : Op K)",
            f"({' '.join(self.names)} w t f o : K)",
            f"(flux : f={self.f(m.flux)})",
            f"(obs : o={self.f(m.observable)})",
            f"(speed : D k={self.f(m.speed)})",
            "(side : E k=0)",
            f"(growth : D w={self.f(m.growth)}*w)",
            "(nw : w≠0)",
            f"(size : w*o=t^{m.power})",
            "(balance : D t=E f)",
            f"(guarded : {self.f(m.guard)}≠0)",
            *(f"(eq{i} : {self.f(e)}=0)" for i, e in enumerate(m.equations)),
        ]
        self.witnesses = {}
        self.nz = {}

    def f(self, e, v="o", expand=False):
        return formula(e, self.syms, self.names + [v], expand)

    def projection(self, name, rel, v):
        p = rel.polynomial
        self.proof.append(f"have {name}poly : {self.f(p, v)}=0 := by")
        if p.has(VALUE):
            self.proof.append(f"  rewrite [{name}]")
        terms = [self.f(x) + f" * eq{i}" for i, x in enumerate(rel.multipliers) if x]
        if terms:
            self.proof.append("  linear_combination " + " +\n    ".join(terms))
        else:
            self.proof.append("  ring")

    def conditions(self):
        for i, h in enumerate(self.q.conditions):
            p = h.polynomial
            n = self.witnesses[p] = f"c{i}"
            f = self.f(p)
            self.proof.append(f"have {n} : {f} ≠ 0 := by")
            if h.kind == "regular":
                r, a, b = map(self.f, h.witness)
                cs = [self.f(x) for x in reversed(sp.Poly(p, self.m.phase).all_coeffs())]
                self.proof.extend(
                    [
                        f"  refine Cross.Trace.regular (D:=D) (x:=k) (r:={a}) (b:={b}) (c:={r})",
                        f"    [{','.join(cs)}] {cs[-1]} (by simp) (by norm_num) ?_ ?_ speed (by ring) (by norm_num)",
                        "  · simp [frozen,dn]",
                        "  · simp only [val]; ring",
                    ]
                )
            else:
                by_guard = h.kind == "guard"
                h0 = "guarded" if by_guard else "escape"
                x = self.m.guard if by_guard else self.q.exceptional
                y = h.witness if by_guard else sp.cancel(x / p)
                self.proof.extend(
                    [
                        "  intro e",
                        f"  apply {h0}",
                        f"  rw [show {self.f(x)}={f}*{self.f(y)} by ring,e,zero_mul]",
                    ]
                )

    def nonzero(self, expr):
        if expr in self.nz:
            return self.nz[expr]
        name = self.nz[expr] = f"nz{len(self.nz)}"
        c, factors = sp.factor_list(expr, self.m.phase)
        proof = f"(by norm_num : {self.f(c)} ≠ 0)"
        for p, n in factors:
            proof = f"(mul_ne_zero {proof} (pow_ne_zero {n} {self.witnesses[p]}))"
        self.proof.append(f"have {name} : {self.f(expr)} ≠ 0 := ne_of_eq_of_ne (by ring) {proof}")
        return name

    def lock(self):
        p = sp.Poly(self.q.flux.answer.polynomial, VALUE)
        coeffs = p.all_coeffs()[::-1]
        table = [self.f(x, expand=True) for x in coeffs]
        j = self.q.index
        n = self.nonzero(coeffs[j])
        self.proof.extend(
            [
                "have fixed : E f=0 := by",
                f"  refine Cross.Trace.locked [{','.join(table)}] {table[j]} (by simp) ?_ ?_ ?_",
                f"  · exact ne_of_eq_of_ne (by ring) {n}",
                "  · simp [frozen,side,dn,dprod]",
                "  · simp only [val]; linear_combination fluxpoly",
                "have fall := Cross.Trace.conserved nw growth size balance fixed",
            ]
        )

    def eliminate(self):
        q = self.q
        if q.survives != 1:
            self.proof.extend(["refine ⟨fixed,fall,?_⟩", "by_contra remaining"])
        proof = self.nonzero(q.content)
        for i, h in enumerate(q.branches):
            p = self.f(h.polynomial, expand=True)
            if h.kind == "removed":
                r, a, b = map(self.f, h.certificate)
                nr = self.nonzero(h.certificate[0])
                self.proof.extend(
                    [
                        f"have r{i} : {p} ≠ 0 := by",
                        f"  refine Cross.Trace.remove D (q:={self.f(h.derivative)}) (r:={a}) (b:={b}) (c:={r}) ?_ (by ring) {nr}",
                        "  simp only [dprod,map_add,map_neg,map_sub,map_zero,Derivation.map_one_eq_zero,dn,speed,fall]; ring",
                    ]
                )
            else:
                y = self.f(sp.cancel(q.survives / h.polynomial))
                self.proof.extend(
                    [
                        f"have r{i} : {p} ≠ 0 := by",
                        "  intro e",
                        "  apply remaining",
                        f"  rw [show {self.f(q.survives)}={p}*{y} by ring,e,zero_mul]",
                    ]
                )
            proof = f"(mul_ne_zero {proof} (pow_ne_zero {h.multiplicity} r{i}))"
        self.proof.extend([f"apply {proof}", "linear_combination obspoly"])

    def source(self):
        q = self.q
        check(q.mode != "limit", "Нет следствия для проверки в Lean. Увеличьте степень или порядок")
        if q.survives != 1:
            goal = f"E f=0 ∧ D o= -{self.f(self.m.growth)}*o ∧ {self.f(q.survives)}=0"
            if q.exceptional != 1:
                goal = f"{self.f(q.exceptional)}=0 ∨ ({goal})"
                self.proof.append("refine or_iff_not_imp_left.mpr ?_")
                self.proof.append("intro escape")
        elif q.exceptional != 1:
            goal = f"{self.f(q.exceptional)}=0"
            self.proof.append("by_contra escape")
        else:
            goal = "False"
        self.conditions()
        if q.mode == "trace":
            self.projection("flux", q.flux.answer, "f")
            self.projection("obs", q.observable.answer, "o")
            self.lock()
            self.eliminate()
        else:
            rel = getattr(q, q.mode).answer
            name = "flux" if q.mode == "flux" else "obs"
            self.projection(name, rel, "o")
            n = self.nonzero(rel.polynomial)
            self.proof.append(f"exact {n} {name}poly")
        return (
            "module\n\npublic import PhysicsCAS.Trace\nimport Mathlib.Tactic.Ring\n"
            "import Mathlib.Tactic.LinearCombination\n\nset_option autoImplicit false\n"
            "set_option maxHeartbeats 32000000\nset_option maxRecDepth 16384\n"
            "set_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n"
            "public section\nnamespace Generated\nopen Cross Cross.Separate\n\n"
            "theorem constraints {K : Type*} [Field K] [CharZero K]\n    "
            + "\n    ".join(self.attrs)
            + " :\n    "
            + goal
            + " := by\n  "
            + "\n  ".join(self.proof)
            + "\n\nend Generated\n\n#print axioms Generated.constraints\n"
            + "".join(f"#print axioms {k}\n" for k in LEMMAS)
        )


def certificate(row):
    from .trace import audit

    audit(row)
    return Emit(analyze(parse(row["input"]))).source()
