"""Emit Lean proofs of analytic feasibility and optimal observation schedules."""

from fractions import Fraction as Q

from . import beams
from .ratio_lean import packed
from .synthesis_lean import _real as R

LEMMAS = tuple(
    "Beam." + name
    for name in [
        "makeGate",
        "mirrorIntegral",
        "Budget.strict",
        "tune",
        "budgets",
        "threshold",
        "factorBound",
        "sourceSquare",
        "balance",
        "triple",
        "global",
        "clock",
        "Gauge.travel",
        "Gauge.transfer",
        "Gauge.noPair",
        "scattering",
        "pairs",
        "Twins.distinct",
        "family",
        "realize",
        "Realized.light",
        "weak",
        "smallParallel",
        "noConjugate",
        "Gap.zoom",
        "Gap.same",
        "compressed",
        "Gap.hide",
        "recover",
        "coverage",
        "isotropic",
        "single",
        "diagonal",
        "Chain.upper",
        "Pack.lower",
        "Barrier.optimal",
        "Barrier.test",
        "Upper.exact",
    ]
)


def analytic(r):
    e, n, edge = map(R, [r["epsilon"], r["rate"], r["edge"]])
    a, b = map(R, [r["budget_lower_closed"], r["budget_upper_open"]])
    m = r["first_integer"]
    low = R(m - 1)
    out = [
        f"""def admissible (s : ℝ) := ∃ d, Budget s {e} d

theorem margin : ∀ s : ℝ, admissible s ↔ {edge}<s := by
  intro s
  rw [admissible, threshold (e:={e}) (by norm_num) (by norm_num)]
  norm_num

theorem first : admissible {R(m)} ∧ ¬admissible {low} ∧
    (∀ j : ℕ, admissible j → {m}≤j) := by
  refine ⟨(margin _).mpr (by norm_num), fun h => ?_, ?_⟩
  · have := (margin _).mp h
    norm_num at this
  intro j hj
  have l : {low}<(j:ℝ) := lt_of_le_of_lt (by norm_num : {low}≤{edge}) ((margin _).mp hj)
  have q : {m - 1}<j := by exact_mod_cast l
  omega

theorem interval : ∀ d, Budget {n} {e} d ↔ d ∈ Ico {a} {b} := by
  intro d
  constructor
  · rintro ⟨_,_,_,_,x,y⟩
    constructor <;> linarith
  rintro ⟨x,y⟩
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_,?_⟩ <;> linarith"""
    ]
    claims = [
        f"(∀ s : ℝ, admissible s ↔ {edge}<s)",
        f"(admissible {R(m)} ∧ ¬admissible {low} ∧ (∀ j : ℕ, admissible j → {m}≤j))",
        f"(∀ d, Budget {n} {e} d ↔ d ∈ Ico {a} {b})",
    ]
    proofs = ["margin", "first", "interval"]
    if r["tuning"]:
        claims.append(f"""(∃! x, x ∈ Ioc (0:ℝ) {a} ∧ output (shade {n}) {e} x=prim (mean (shape {n}) {e}) 1 ∧
      ∃ k E M, Realized {n} {e} x (shape {n}) (shade {n}) k E M)""")
        proofs.append(f"Beam.family ((interval {a}).mpr ⟨le_rfl,by norm_num⟩)")
    else:
        claims.append(f"(¬admissible {n})")
        proofs.append("fun h => by have := (margin _).mp h; norm_num at this")
    return out, claims, proofs


def member(i, n, v="h"):
    val = f"Or.inl {v}" if i + 1 < n else v
    for _ in range(i):
        val = f"Or.inr ({val})"
    return val


def misses(windows, x, y, name):
    rows = [
        f"private theorem {name} : ∀ t ∈ observed, outsideGap {R(x)} {R(y)} t := by",
        "  intro t h",
    ]
    if not windows:
        return "\n".join(rows + ["  exact False.elim h"])
    rows.append("  change " + " ∨ ".join(f"t ∈ Icc {R(a)} {R(b)}" for a, b in windows) + " at h")
    if len(windows) > 1:
        rows.append("  rcases h with " + "|".join(["h"] * len(windows)))
    for a, b in windows:
        if b <= x:
            rows.append("  · exact Or.inl (h.2.trans (by norm_num))")
        else:
            beams.check(a >= y)
            rows.append("  · exact Or.inr (le_trans (by norm_num : " + R(y) + "≤" + R(a) + ") h.1)")
    return "\n".join(rows)


def plan(r):
    windows, N = beams.parse(r["input"])
    z = r["selected"]
    w = R(r["max_gap"])
    terms = " ∨ ".join(f"t ∈ Icc {R(x)} {R(y)}" for x, y in windows) or "False"
    obs = ("{t | " + terms + "}") if windows else "∅"
    out = [
        f"def observed : Set ℝ := {obs}",
        "def times : List ℝ := [" + ",".join(map(R, z)) + "]",
        "def F : Finset ℝ := times.toFinset",
    ]
    placement = f"Placement observed {N} F {w}"
    parts = [
        f"theorem placed : {placement} := by",
        "  refine ⟨times.toFinset_card_le.trans (by decide),?_,Chain.upper ?_⟩",
        "  · intro t ht",
        "    change t ∈ times.toFinset at ht",
        "    rw [List.mem_toFinset] at ht",
    ]
    if not z:
        parts.append("    simp [times] at ht")
    else:
        parts.append("    simp only [times,List.mem_cons,List.not_mem_nil,or_false] at ht")
        parts.append(
            "    rcases ht with "
            + "|".join(["rfl"] * len(z))
            + (" <;> " if len(z) > 1 else "; ")
            + "constructor <;> norm_num"
        )
    for l, u in r["chain"]:
        parts.append(f"  refine Chain.link {R(l)} {R(u)} (by norm_num) (by norm_num) ?_ ?_")
        if l in z and l == u:
            parts.append(f"  · exact sensor (F:=times) {R(l)} (by simp [times])")
        else:
            index = windows.index((Q(l), Q(u)))
            parts.append("  · exact fun _ h => Or.inl (" + member(index, len(windows)) + ")")
    parts.append("  exact Chain.stop (by norm_num)")
    out.append("\n".join(parts))
    claims = [placement]
    proofs = ["placed"]
    if w == R("0"):
        claims.append("(¬Room (observed ∪ ↑F))")
        proofs.append("Upper.exact placed.2.2")
        claims.append("(∀ D : ℝ, 0<D → ¬Ambiguous (observed ∪ ↑F) D)")
        proofs.append("fun _ hd ha => Upper.exact placed.2.2 ((coverage hd).mp ha)")
    else:
        holes = [tuple(map(Q, q)) for q in r["missed"]]
        for i, (x, y) in enumerate(holes):
            out.append(misses(windows, x, y, f"gap{i}"))
        barrier = f"Barrier observed {N} {w}"
        parts = [f"theorem unavoidable : {barrier} := by", "  apply Pack.lower"]
        for x, y in r["packing"]:
            i = next(i for i, (a, b) in enumerate(holes) if a <= Q(x) and Q(y) <= b)
            parts.append(f"""  refine Pack.slot {R(x)} {R(y)} (by norm_num) (by constructor <;> norm_num) (by norm_num) ?_ ?_
  · intro t ht
    rcases gap{i} t ht with h|h
    · exact Or.inl (h.trans (by norm_num))
    exact Or.inr (le_trans (by norm_num) h)""")
        parts.append("  exact Pack.nil")
        out.append("\n".join(parts))
        claims.extend(
            [
                barrier,
                f"(∀ G : Finset ℝ, ∀ u : ℝ, Placement observed {N} G u → {w}≤u)",
                f"(∀ G : Finset ℝ, G.card≤{N} → ∀ D : ℝ, 0<D → Ambiguous (observed ∪ ↑G) D)",
            ]
        )
        proofs.extend(
            [
                "unavoidable",
                "fun _ _ => unavoidable.optimal",
                "fun G k _ h => unavoidable.test G k h",
            ]
        )
        x, y = r["witness"]
        claim = f"Missing (observed ∪ ↑F) {R(x)} {R(y)}"
        i = next(i for i, (a, b) in enumerate(holes) if a <= Q(x) and Q(y) <= b)
        seq = [
            f"""theorem spot : {claim} := by
  refine ⟨by constructor <;> norm_num,?_⟩
  intro t ht
  rcases ht with h|h
  · rcases gap{i} t h with h|h
    · exact Or.inl (h.trans (by norm_num))
    exact Or.inr (le_trans (by norm_num) h)
  change t ∈ F at h"""
        ]
        if z:
            seq += [
                "  simp only [F,List.mem_toFinset,times,List.mem_cons,List.not_mem_nil,or_false] at h",
                "  rcases h with "
                + "|".join(["rfl"] * len(z))
                + (" <;> " if len(z) > 1 else "; ")
                + "norm_num [outsideGap]",
            ]
        else:
            seq += ["  simp [F,times] at h"]
        out.append("\n".join(seq))
        claims.extend(
            [claim, f"({R(y)}-{R(x)}={w})", f"(∀ D : ℝ, 0<D → ∃ k E, Hidden {R(x)} {R(y)} D k E)"]
        )
        proofs.extend(["spot", "by norm_num", "fun _ h => spot.1.hide h"])
    return out, claims, proofs


def certificate(r):
    beams.audit(r)
    parts, claims, proofs = analytic(r) if "rate" in r else plan(r)
    header = """import PhysicsCAS.Beams

noncomputable section
namespace Generated
open Beam Set
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000"""
    statement = "theorem constraints :\n    " + " ∧\n    ".join(claims) + " :=\n  " + packed(proofs)
    end = "end Generated\n\n#print axioms Generated.constraints\n" + "".join(
        f"#print axioms {k}\n" for k in LEMMAS
    )
    return "\n\n".join([header, *parts, statement, end])
