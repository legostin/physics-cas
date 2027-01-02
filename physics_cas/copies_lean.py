"""Specialize the tensor, distance and field theorems to rational data."""

from fractions import Fraction as Q

from . import copies
from . import copy_algebra as alg
from .synthesis_lean import _real as R

LEMMAS = tuple(
    "CopyBound." + n
    for n in (
        "test",
        "pivot",
        "no_pivot",
        "Cubic.criterion",
        "Wave.invisible",
        "Wave.single",
        "Wave.boost",
        "Nearest.exact_distance",
        "Nearest.criterion",
        "Nearest.peak_bounds",
        "Nearest.relative",
        "Nearest.peak_frame",
        "Nearest.equality",
        "sharp",
        "fields",
        "demands",
    )
)
HEADER = """import PhysicsCAS.Copies
import Mathlib.Tactic.FinCases

noncomputable section
namespace Generated
open CopyBound CopyBound.Nearest CopyBound.Wave
open scoped Matrix
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000"""


def num(z):
    return f"(⟨{z[0]}, {z[1]}⟩ : ℂ)"


def matrix(q):
    return "!![" + ";\n     ".join(", ".join(num(x) for x in row) for row in q) + "]"


def tensor(r):
    q = alg.tensor(r["input"])
    q2 = alg.table(alg.multiply(q, q))
    a, b = map(num, [r["quadratic"], r["cubic"]])
    defs = [
        f"def datum : Tensor :=\n  {matrix(r['matrix'])}",
        f"private def product : Tensor :=\n  {matrix(q2)}",
        """private theorem multiplication : datum*datum=product := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [Complex.ext_iff,datum,product,Matrix.mul_apply,Fin.sum_univ_succ]""",
        f"""private theorem i2 : I₂ datum={a} := by
  rw [I₂,multiplication]
  norm_num [product,Matrix.trace,Fin.sum_univ_succ,Complex.ext_iff]""",
        f"""private theorem i3 : I₃ datum={b} := by
  rw [I₃,multiplication]
  norm_num [product,datum,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ,Complex.ext_iff]""",
    ]
    scalar = "I₂ datum^3=6*I₃ datum^2"
    if not r["passes_scalar_test"]:
        scalar = "¬ (" + scalar + ")"
    defs.append(f"""private theorem scalar : {scalar} := by
  rw [i2,i3]
  norm_num [Complex.ext_iff,pow_succ]""")
    if r["single"]:
        w = r["witness"]
        z = "![" + ", ".join(num(x) for x in w["vector"]) + "]"
        factor = num(w["coefficient"])
        defs.append(f"""def vector : Vector3 := {z}
def factor : ℂ := {factor}

private theorem rebuilt : datum=copy factor vector := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [datum,copy,factor,vector,line,shift,dot,Fin.sum_univ_succ,
      Complex.ext_iff,Complex.div_re,Complex.div_im,Complex.normSq_apply,sq]""")
        conclusion = "datum=copy factor vector ∧ Fits datum"
        answer = "⟨rebuilt,by rw [rebuilt]; exact fits_copy _ _⟩"
    else:
        t = num(r["shift"])
        i, j, k = r["failed_minor"]["indices"]
        if r["quadratic"] == ["0", "0"]:
            proof = "apply root_zero\n  exact i2"
        else:
            proof = "apply root_nonzero i2 i3 <;> norm_num [Complex.ext_iff]"
        defs.append(f"""private theorem shiftValue : root datum={t} := by
  {proof}

private theorem blocked : ¬ Fits datum := by
  apply rejects_minor _ {i} {j} {k} shiftValue
  norm_num [datum,Complex.ext_iff]""")
        conclusion = "¬ Fits datum"
        answer = "blocked"
    defs.append(f"""theorem constraints : I₂ datum={a} ∧ I₃ datum={b} ∧ ({scalar}) ∧ {conclusion} :=
  ⟨i2,i3,scalar,{answer}⟩""")
    return defs


def field(r):
    eps = R(Q(r["input"]["error"]))
    lower, upper = map(R, r["intensity"])
    l, u = map(R, r["parameter"])
    return [
        f"""theorem constraints : FieldBounds {R(r["scale"])} {eps} {lower} {upper} := by
  apply field_window (l:={l}) (u:={u})
  all_goals norm_num [budget,floorAt]"""
    ]


def wave(r):
    d, n = map(num, r["effective"])
    a, b = map(R, r["squared_amplitudes"])
    lo, hi = map(R, r["distance_sq"])
    goal = f"Minimum (family d n) {lo} {hi}"
    hdr = f"""def d : ℂ := {d}
def n : ℂ := {n}

private theorem da : ‖d‖^2={a} := by norm_num [d,Complex.sq_norm,Complex.normSq_apply]
private theorem nb : ‖n‖^2={b} := by norm_num [n,Complex.sq_norm,Complex.normSq_apply]"""
    if r["single"]:
        decision = "Fits (family d n)"
        branch = "exact perfect classification"
    else:
        decision = "¬ Fits (family d n)"
        if r["branch"] == "axial":
            branch = f"""have h := axial_window (A:={a}) (B:={b}) (by norm_num) (by norm_num)
    (by norm_num [gap]) d n da nb
  exact h.relax (by norm_num) (by norm_num)"""
        else:
            l, u = map(R, r["squared_tilt"])
            branch = f"""have h := window (A:={a}) (B:={b}) (l:={l}) (u:={u}) (by norm_num)
    (by norm_num) (by norm_num [Nearest.Bracket,Set.mem_Icc,probe]) d n da nb
  exact h.relax (by norm_num [cost,shape,min_def]) (by norm_num [cost,shape,min_def])"""
    defs = [
        hdr,
        f"""private theorem classification : {decision} := by
  rw [single]
  norm_num [d,n,Complex.ext_iff]

private theorem result : {goal} := by
  {branch}""",
    ]
    proof = "⟨classification,result⟩"
    if "budget_sq" in r:
        e = R(r["budget_sq"])
        claim, answer = {
            "excluded": (f"¬ Feasible (family d n) {e}", "result.reject (by norm_num)"),
            "compatible": (f"Feasible (family d n) {e}", "result.accept (by norm_num)"),
            "undecided": (f"{lo} ≤ {e} ∧ {e} < {hi}", "by norm_num"),
        }[r["status"]]
        goal += f" ∧ {claim}"
        proof = "⟨classification,result," + answer + "⟩"
    goal = f"{decision} ∧ {goal}"
    if "error" in r["input"]:
        eps = R(Q(r["input"]["error"]))
        goal = f"{eps}^2 * power (family d n) = {e} ∧ {goal}"
        proof = f"⟨by rw [power_family,da,nb]; norm_num,{proof}⟩"
    if "boost" in r["input"]:
        b0 = R(Q(r["input"]["boost"]))
        n0 = num(alg.pair(alg.scalar(r["input"]["n"])))
        defs.append(f"""def original : ℂ := {n0}
def frame : Prop := ∃ M : Tensor, Mᵀ*M=1 ∧ M.det=1 ∧
    M * family d original * Mᵀ = family d n

private theorem shifted : frame := by
  have h : n = (({b0} : ℂ))^2*original := by
    norm_num [Complex.ext_iff,n,original,pow_succ]
  rw [frame,h]
  exact Wave.boost {b0} (by norm_num) d original""")
        goal = "frame ∧ " + goal
        proof = f"⟨shifted,{proof}⟩"
    defs.append(f"theorem constraints : {goal} :=\n  {proof}")
    return defs


def uniform(r):
    data = r["input"]
    v = R(Q(data["error"])) + "^2" if "error" in data else R(Q(data["error_sq"]))
    if r["status"] == "always_compatible":
        return [
            f"""theorem constraints : Half.Covers ({v}) := by
  norm_num [Half.optimal]"""
        ]
    return [
        f"""theorem constraints : ¬ Half.Covers ({v}) ∧
    ∀ Q : Tensor, Fits Q → ({v})*power Half.extreme < power (Half.extreme-Q) := by
  constructor
  · rw [Half.optimal]
    norm_num
  intro Q h
  apply lt_of_lt_of_le _ (show 3/2 ≤ power (Half.extreme-Q) from Half.sharp.2.2.2.2 ⟨Q,h,rfl⟩)
  rw [Half.sharp.2.2.1]
  norm_num"""
    ]


def summaries(row):
    coords = ", ".join(R(x) for pair in row["intervals"] for x in pair)
    h = R(row["intervals"][0][1])
    q = R(row["corner_abs_sq"])
    a = R(row["allowance"]["absolute_sq"])
    k = R(row["allowance"]["relative_sq"])
    yes = "" if row["compatible_exists"] else "¬ "
    no = "" if row["excluded_exists"] else "¬ "
    full = (
        f"∀ l : ℝ, l ∈ window.readings ↔ 0 ≤ l ∧ l ≤ {h}/2-Real.sqrt {q}/4"
        if row["compatible_exists"]
        else "∀ l : ℝ, l ∉ window.readings"
    )
    return [
        f"""def window : Gain.Box := ⟨{coords}⟩

theorem constraints :
    ({full}) ∧
    ({yes}window.MayFit {a} {k}) ∧ ({no}window.MayMiss {a} {k}) := by
  have v : window.Valid := by norm_num [window,Gain.Box.Valid]
  have d : ‖window.nearest‖^2 = {q} := by
    norm_num [window,Gain.Box.nearest,Complex.sq_norm,Complex.normSq_apply,max_def,min_def]
  obtain ⟨e,f,g⟩ := Gain.readout window v {a} {k} {q} (by norm_num) (by norm_num) d
  refine ⟨fun l => ?_,?_,?_⟩
  · simp only [e]
    norm_num [window]
  · simp only [f]
    norm_num [window]
  · simp only [g]
    norm_num [window]"""
    ]


def certificate(r):
    from .copy_laws_lean import discover

    copies.audit(r)
    parts = [
        HEADER.replace(
            "PhysicsCAS.Copies",
            {"uniform": "PhysicsCAS.Half", "summary": "PhysicsCAS.GainBox"}.get(
                r["input"]["mode"], "PhysicsCAS.Copies"
            ),
        ),
        *{
            "summary": summaries,
            "uniform": uniform,
            "tensor": tensor,
            "wave": wave,
            "field": field,
            "discover": discover,
        }[r["input"]["mode"]](r),
    ]
    parts.append(
        "end Generated\n\n#print axioms Generated.constraints\n"
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
    return "\n\n".join(parts)
