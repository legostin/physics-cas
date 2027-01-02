"""Generate exact matrix, common-root and smooth-wave certificates."""

from fractions import Fraction as Q
from itertools import combinations

from . import pulses
from .ratio_lean import packed
from .synthesis_lean import _real as R

LEMMAS = tuple(
    group + "." + s
    for group, names in (
        ("LinearFlow", "solve"),
        (
            "Pulse",
            "rays wronskian Frame.carry forceZero firstLoss Family.focus Family.band shoot tune smoothPulse balance Pair.both powerFormula scalarTest runPair complete bracket atlas firstFocus strength peakBound tunedLower limited robust distinctRatios",
        ),
        (
            "Brinkmann",
            "inverse symmetric compatible trace tide closed free null source train components trajectory Geodesic.rays Geodesic.increment mirror realize Match.read Match.matter extremes",
        ),
    )
    for s in names.split()
)


def expr(row, x="t"):
    return " + ".join(f"{R(q)} * {x}^{i}" for i, q in enumerate(row) if Q(q)) or "(0 : ℝ)"


def recurrence(limit):
    table = pulses.powers(limit)
    out = ["private theorem step0 (t : ℝ) : coeff t 0=((0 : ℝ),(1 : ℝ)) := rfl"]
    for n in range(1, limit + 1):
        a, b = map(pulses.row, table[n])
        out.append(f"""private theorem step{n} (t : ℝ) : coeff t {n}=({expr(a)},{expr(b)}) := by
  conv_lhs => rw [show ({n}:ℕ)={n - 1}+1 by decide,coeff,step{n - 1}]
  apply Prod.ext <;> dsimp <;> ring""")
    return out


def degree(g):
    cells = [(q, n) for n, q in enumerate(g) if Q(q)]
    term = "(degreeTerm _ (by decide))"
    d = term
    for _ in cells[1:]:
        d = f"(degreeSum {d} {term})"
    poly = " + ".join(f"C {R(q)} * X^{n}" for q, n in cells)
    return f"""private def P : ℝ[X] := {poly}

private theorem link (t : ℝ) : P.eval t=G t := by
  simp [P,G]

private theorem size : P.natDegree ≤ {len(g) - 1} :=
  {d}"""


def condition(jobs):
    return " ∧ ".join(f"Acts M {n} {R(s)}" for n, s in jobs)


def reduction(record):
    jobs = record["conditions"]
    ns = ", ".join(f"step{n}" for n in sorted({n for n, _ in jobs}))
    witnesses = [f"a{k}" for k in range(2 * len(jobs))]
    names = packed([packed(witnesses[i : i + 2]) for i in range(0, len(witnesses), 2)])
    mul = " + ".join(
        f"({expr(w, 'M.tr')})*{t}"
        for t, w in zip(witnesses, record["combination"], strict=True)
        if any(map(Q, w))
    )
    steps = [
        f"""def G (t : ℝ) := {expr(record["common"])}

def good (M : Mat) : Prop := {condition(jobs)}

theorem criterion : ∀ M, M.det=1 → -2<M.tr → M.tr<2 → (good M ↔ G M.tr=0) := by
  intro M d l r
  unfold good G
  simp only [scalarTest d l r,{ns}]
  constructor
  · rintro {names}
    linear_combination {mul}
  · intro h"""
    ]
    if len(record["common"]) == 1:
        steps.append("    norm_num at h")
    else:
        holes = packed(["⟨?_,?_⟩" for _ in jobs])
        steps.append("    refine " + holes)
        for w in record["factors"]:
            steps.append(
                f"    · linear_combination ({expr(w, 'M.tr')})*h"
                if any(map(Q, w))
                else "    · ring"
            )
    return "\n".join(steps)


def roots(record):
    z = record["traces"]
    if not z:
        return ("∀ t : ℝ, G t≠0", "  intro t\n  norm_num [G]")
    names = [f"r{i}" for i in range(len(z))]
    bounds = []
    steps = []
    for i, (a, b) in enumerate(z):
        v = names[i]
        if a == b:
            bounds.append(f"{v}={R(a)}")
            steps.extend(
                [
                    f"  let {v} := {R(a)}",
                    f"  have b{i} : {bounds[-1]} := rfl",
                    f"  have h{i} : G {v}=0 := by norm_num [{v},G]",
                ]
            )
        else:
            bounds.append(f"{v} ∈ Ioo {R(a)} {R(b)}")
            steps.append(f"""  obtain ⟨{v},b{i},h{i}⟩ := bracket (f:=G) (a:={R(a)}) (b:={R(b)})
    (by unfold G; fun_prop) (by norm_num) (by norm_num [G])""")
    eq = " ∨ ".join(f"x={v}" for v in names)
    claim = (
        "∃ "
        + " ".join(names)
        + " : ℝ,\n    "
        + " ∧\n    ".join(bounds + [f"∀ x : ℝ, G x=0 ↔ {eq}"])
    )
    seq = ["b" + str(i) for i in range(len(z))]
    steps.append("  refine " + packed(names + seq + ["?_"]))
    for i, (a, b) in enumerate(z):
        if i == len(z) - 1:
            break
        j = i + 1
        l = f"b{i}.2" if a != b else f"b{i}.le"
        r = f"b{j}.1" if z[j][0] != z[j][1] else f"b{j}.ge"
        steps.append(f"  have t{i} : r{i}<r{j} := by linarith only [{l},{r}]")
    disjoint = []
    for i, j in combinations(range(len(z)), 2):
        lt = f"t{i}"
        for k in range(i + 1, j):
            lt = f"({lt}).trans t{k}"
        disjoint.append(f"({lt}).ne")
    cells = "{" + ",".join(names) + "}"
    simp = ", ".join(["Z", *disjoint])
    cases = "|".join(["rfl"] * len(z))
    ins = "Finset.mem_insert," if len(z) > 1 else ""
    direct = "".join(f"\n    · exact h{i}" for i in range(len(z)))
    conclude = f"rcases hx with {cases}{direct}" if len(z) > 1 else "exact hx.symm ▸ h0"
    steps.append(f"""  let Z : Finset ℝ := {cells}
  have count : Z.card={len(z)} := by simp [{simp}]
  have cover : ∀ x ∈ Z, G x=0 := by
    intro x hx
    simp only [Z,{ins}Finset.mem_singleton] at hx
    {conclude}""")
    steps.append("""  intro x
  rw [complete (f:=G) (p:=P) (Z:=Z) link (by norm_num [G]) (by rw [count]; exact size) cover]
  simp [Z]""")
    return claim, "\n".join(steps)


def case(i, record):
    prefix = f"Test{i}"
    claim, proof = roots(record)
    parts = [f"namespace {prefix}", reduction(record)]
    if record["traces"]:
        parts.append(degree(record["common"]))
    parts.append(f"theorem spectrum :\n    {claim} := by\n{proof}")
    modal = """∀ t, -2<t → t<2 → G t=0 → ∀ h, Bump h → ∀ r,
      ∃ z A B, Pair h r z t A B ∧ good (B.mul A) ∧ good (A.mul B)"""
    rule = "∀ M : Mat, M.det=1 → -2<M.tr → M.tr<2 → (good M ↔ G M.tr=0)"
    parts.append(f"""theorem realization : {modal} :=
  fun _ l r h _ b q => atlas good G criterion l r h b q

def Result : Prop := ({rule}) ∧
    ({claim}) ∧
    ({modal})

theorem checked : Result := ⟨criterion,spectrum,realization⟩

end {prefix}""")
    return "\n\n".join(parts)


def certificate(r):
    pulses.audit(r)
    tests = r["search"]
    limit = max(n for w in tests for n, _ in w["conditions"])
    out = [
        """-- The trace is strictly between -2 and 2.
import PhysicsCAS.Pulses

noncomputable section
namespace Generated
open Pulse Polynomial Set
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false""",
        *recurrence(limit),
    ]
    for i, test in enumerate(tests):
        out.append(case(i, test))
    claims = [f"Test{i}.Result" for i in range(len(tests))]
    proofs = [f"Test{i}.checked" for i in range(len(tests))]
    if "wave" in r:
        claims.append("""(∀ h, Bump h → ∀ r, -1≤r →
      ∃ z, Brinkmann.Match (first h r z) (second h r z) (field h r z) r z)""")
        proofs.append("fun _ b _ l => Brinkmann.realize b l")
        claims.append("""(∀ r ∈ Icc (-1:ℝ) 1, ∃ z ∈ Ioc critical 48,
      Brinkmann.Match (first plateau r z) (second plateau r z) (field plateau r z) r z)""")
        proofs.append("fun _ hr => limited hr")
    out.append("theorem constraints :\n    " + " ∧\n    ".join(claims) + " :=\n  " + packed(proofs))
    out.extend(
        [
            "end Generated",
            "#print axioms Generated.constraints\n"
            + "".join(f"#print axioms {s}\n" for s in LEMMAS),
        ]
    )
    return "\n\n".join(out)
