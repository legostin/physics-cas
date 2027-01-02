"""Compile polynomial identities and a finite cover to stand-alone Lean statements."""

from fractions import Fraction as Q
from itertools import combinations

from . import rosen
from .compare_lean import witness
from .ratio_lean import packed
from .synthesis_lean import _real as R

LEMMAS = tuple(
    "Rosen." + s
    for s in [
        "inverse",
        "torsion",
        "compatible",
        "curvature",
        "solve",
        "necessary",
        "firstIntegrals",
        "velocity",
        "tracks",
        "initial",
        "readout",
        "transfer",
        "threshold",
        "meanValue",
        "allCounts",
        "distinct",
        "unfoldClock",
        "convertStep",
        "geodesic",
        "trajectory",
        "crossing",
        "stage",
        "focusing",
        "prediction",
        "separation",
        "adjacent",
        "isolatedPeak",
    ]
)


def expr(row):
    return " + ".join(f"{R(x)} * x^{i}" for i, x in enumerate(row) if Q(x)) or "(0 : ℝ)"


def diff(row):
    return [str(i * Q(v)) for i, v in enumerate(row) if i]


def derivative(row):
    terms = [
        f"(((hasDerivAt_id' x).fun_pow {i}).const_mul {R(v)})" for i, v in enumerate(row) if Q(v)
    ]
    h = terms[0]
    for q in terms[1:]:
        h = f"({h}.add {q})"
    return h


def wave_proof(m):
    N = m["count"]
    c, M, mu = map(R, (m["argmax"], m["maximum"], m["mean"]))
    f = m["profile"]
    r = m["primitive"]
    setup = f"""def P (x : ℝ) := {expr(f)}
def D (x : ℝ) := {expr(m["derivative"])}
def Q (x : ℝ) := {expr(m["factor"])}
def W (x : ℝ) := {expr(r)}
def DW (x : ℝ) := {expr(diff(r))}

private theorem geometry : Envelope P D Q {c} {M} := by
  refine ⟨by norm_num [P],?_,?_,?_,by constructor <;> norm_num,?_,?_⟩
  · intro x
    convert {derivative(f)} using 1
    · rfl
    unfold D
    ring
  · unfold D
    fun_prop
  · unfold Q
    fun_prop
  · intro x
    unfold strain D Q
    ring
  · intro x hx
    have : 0≤x := hx.1
    unfold Q
    positivity

private theorem integralTest : Average D W DW {mu} := by
  refine ⟨by norm_num,?_,?_⟩
  · intro x
    convert {derivative(r)} using 1
    · rfl
    unfold DW
    ring
  · intro x
    unfold strain D W DW
    ring
"""
    claim = f"""∀ n : ℕ, 0<n →
    ((∃ e, Solution (profile P n) (Rosen.slope D n) e) ↔ n≤{N}) ∧
    (n≤{N} → Outcome P D {mu} n)"""
    proof = f"""  intro n hn
  have h := cutoff geometry {N} (by norm_num) (by norm_num) (by norm_num) hn
  refine ⟨h,fun u => allCounts geometry integralTest hn ?_⟩
  exact (threshold geometry hn).mp (h.mpr u)"""
    return setup, claim, proof


def fold(items, fn):
    t = items[-1]
    for a in reversed(items[:-1]):
        t = fn(a, t)
    return t


def pick(index, count, h):
    step = h if index == count - 1 else f"(min_le_of_left_le {h})"
    for _ in range(index):
        step = f"(min_le_of_right_le {step})"
    return step


class Writer:
    def __init__(self, r):
        self.r = r
        self.s = r["sensor"]
        self.lines = []
        self.claims = []
        self.names = []

    def theorem(self, name, claim, proof):
        self.lines.append(f"theorem {name} :\n    {claim} := by\n{proof}")
        self.names.append(name)
        self.claims.append("(" + claim + ")")

    def slab(self):
        setup, claim, proof = wave_proof(self.r["model"])
        self.lines.append(setup)
        self.theorem("frequencies", claim, proof)

    def definitions(self):
        self.names0 = fs = [f"curve{i}" for i in range(len(self.r["curves"]))]
        for name, row in zip(fs, self.r["curves"], strict=True):
            self.lines.append(f"def {name} (x : ℝ) := {expr(row)}")
        for i, n in enumerate(self.r["orders"]):
            self.theorem(
                f"reduction{i}",
                f"∀ x : ℝ, sample D {n} x={fs[i]} x",
                f"  intro x\n  simp only [sample,harmonic,strain,D,{fs[i]}]\n  ring",
            )
            self.theorem(
                f"reading{i}",
                f"∀ z : Launch, z.L≠0 → ∀ s : ℝ, observed (profile P {n}) "
                f"(Rosen.slope D {n}) z s={fs[i]} (sin s^2)",
                f"  intro z hz s\n  rw [prediction ((frequencies {n} (by decide)).2 (by decide)) hz,reduction{i}]",
            )
        self.pairs = list(combinations(range(len(fs)), 2))
        self.gaps = [f"|{fs[i]} x - {fs[j]} x|" for i, j in self.pairs]
        self.lines.append("def score (x : ℝ) := " + fold(self.gaps, lambda a, b: f"min {a} ({b})"))

    def window(self, i, cell, cap):
        l, u = map(Q, cell["slab"])
        a, b = cell["pair"]
        g, h = self.names0[a], self.names0[b]
        controls = list(map(Q, cell["controls"]))
        pick0 = pick(self.pairs.index((a, b)), len(self.pairs), "pair")
        lines = [
            f"""private theorem part{i} (x : ℝ) (hl : {R(l)}≤x) (hr : x≤{R(u)}) :
    score x ≤ {R(cap)} := by
  have ha : 0≤x-{R(l)} := sub_nonneg.mpr hl
  have hb : 0≤{R(u)}-x := sub_nonneg.mpr hr"""
        ]
        for j, sgn in enumerate((1, -1)):
            y = witness([cap + sgn * c for c in controls], l, u)
            val = f"{R(cap)} {'+' if sgn > 0 else '-'} ({g} x - {h} x)"
            lines.append(f"""  have u{j} : 0 ≤ {val} := by
    exact le_trans (by positivity : 0 ≤ {y}) (le_of_eq (by unfold {g} {h}; ring))""")
        lines.append(f"""  have pair : |{g} x - {h} x| ≤ {R(cap)} := abs_le.mpr ⟨by linarith,by linarith⟩
  exact {pick0}""")
        self.lines.append("\n".join(lines))

    def cover(self, cover, name, cap):
        l = R(cover[0]["slab"][0])
        u = R(cover[-1]["slab"][1])
        for i, w in enumerate(cover):
            self.window(f"{name}{i}", w, cap)
        hi = R(cap)
        steps = ["  intro x hl hr"]
        for i, w in enumerate(cover[:-1]):
            bound = R(w["slab"][1])
            steps.extend(
                [
                    f"  rcases le_total x {bound} with t|t",
                    f"  · exact part{name}{i} x {'hl' if i == 0 else 'h' + str(i)} t",
                    f"  have h{i + 1} := t",
                ]
            )
        idx = len(cover) - 1
        steps.append(f"  exact part{name}{idx} x {'hl' if idx == 0 else 'h' + str(idx)} hr")
        self.theorem(name, f"∀ x : ℝ, {l}≤x → x≤{u} → score x≤{hi}", "\n".join(steps))

    def sensor(self):
        s = self.s
        self.definitions()
        self.cover(s["cover"], "ceiling", Q(s["upper"]))
        l, u = map(R, s["range"])
        x = R(s["x"])
        lo, hi = R(s["lower"]), R(s["upper"])
        proofs = [
            f"(by norm_num [{self.names0[a]},{self.names0[b]},abs_of_nonneg,abs_of_nonpos])"
            for a, b in self.pairs
        ]
        low = fold(proofs, lambda a, b: f"(le_min {a}\n    {b})")
        self.theorem(
            "point",
            f"{l}≤{x} ∧ {x}≤{u} ∧ {lo}≤score {x}",
            f"  refine ⟨by norm_num,by norm_num,?_⟩\n  unfold score\n  exact {low}",
        )
        eps = R(s["error"])
        facts = {
            "separated": f"2*{eps}<{lo}",
            "overlap": f"{hi}≤2*{eps}",
            "unresolved": f"{lo}≤2*{eps} ∧ 2*{eps}<{hi}",
        }
        self.theorem("noise", facts[s["status"]], "  norm_num")

        pairs = " ∨\n    ".join(
            f"(∃ y : ℝ, |y-{self.names0[a]} x|≤{eps} ∧ |y-{self.names0[b]} x|≤{eps})"
            for a, b in self.pairs
        )
        self.lines.append("def ambiguous (x : ℝ) : Prop :=\n    " + pairs)
        self.theorem(
            "bands",
            f"∀ x, ambiguous x ↔ score x ≤ 2*{eps}",
            "  intro x\n  simp only [ambiguous,separation,score"
            + (",min_le_iff" if len(self.pairs) > 1 else "")
            + "]",
        )
        if s["status"] == "separated":
            self.theorem(
                "distinguishes",
                f"¬ ambiguous {x}",
                f"  exact mt (bands {x}).mp (lt_of_lt_of_le noise point.2.2).not_ge",
            )
        if s["status"] == "overlap":
            self.theorem(
                "impossible",
                f"∀ x, {l}≤x → x≤{u} → ambiguous x",
                "  exact fun x hl hr => (bands x).mpr ((ceiling x hl hr).trans noise)",
            )
        if self.r["orders"]:
            self.theorem(
                "placement",
                f"∀ x, {l}≤x → x≤{u} → ∃ s ∈ Set.Icc (0:ℝ) π, sin s^2=x ∧ sin (π-s)^2=x",
                "  exact fun x hl hr => stage ⟨le_trans (by norm_num) hl,le_trans hr (by norm_num)⟩",
            )

        if s.get("crossing"):
            from .rosen_peak_lean import peak

            peak(self, s["crossing"])

    def finish(self):
        if self.r["model"]:
            self.slab()
        if self.s:
            self.sensor()
        self.lines.append(
            "theorem constraints :\n    "
            + " ∧\n    ".join(self.claims)
            + " :=\n  "
            + packed(self.names)
        )
        return "\n\n".join(self.lines)


def certificate(r):
    rosen.audit(r)
    return (
        "-- Exact wave and/or sensor certificate. All noise bands are closed.\n"
        "import PhysicsCAS.Rosen\n\nnoncomputable section\nnamespace Generated\n"
        "open Rosen Real\nset_option maxHeartbeats 14000000\nset_option maxRecDepth 24000\n"
        "set_option linter.unusedVariables false\n\n"
        + Writer(r).finish()
        + "\n\nend Generated\n\n#print axioms Generated.constraints\n"
        + "".join(f"#print axioms {s}\n" for s in LEMMAS)
    )
