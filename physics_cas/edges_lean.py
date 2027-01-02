"""Proofs of the sharp integer theorem, tunings and both interval quantifiers."""

from fractions import Fraction as Q

from . import edges
from .ratio_lean import packed
from .synthesis_lean import _real as R

LEMMAS = tuple(
    "Beam.Edge." + s
    for s in [
        "below",
        "above",
        "trueMass",
        "moment",
        "rampMirror",
        "area",
        "second",
        "sandwich",
        "measured",
        "excess",
        "root",
        "unitImpossible",
        "impossible",
        "peakRange",
        "attained",
        "realCap",
        "realThreshold",
        "smoothThreshold",
        "integer",
        "criticalRange",
        "atBoundary",
        "inverse",
        "rateLaw",
        "fullTest",
        "capped",
        "window",
        "guarantee",
        "ruledOut",
        "Schedule.possible",
        "Schedule.guaranteed",
        "Schedule.first",
        "fence",
        "aboveFence",
        "belowFence",
    ]
) + (
    "Beam.Regular.realize",
    "Beam.Twins.distinct",
)


def wave(r):
    e, n, d = map(R, (r["epsilon"], r["rate"], r["max_mu"]))
    lo, hi = r["first_integer_bounds"]
    declarations = [
        f"private theorem positive : 0<{e} := by norm_num",
        f"private theorem small : {e}≤1 := by norm_num",
    ]
    claims = [
        f"(∀ j : ℕ, 0<j → (((∃ a, Match j {e} a) ↔ 3≤j) ∧ ((∃! a, Solution j {e} a) ↔ 3≤j)))",
        f"Window {e} {d} {lo} {hi}",
        f"(∀ u : ℝ, 2≤u → ((∃! a, Match u {e} a) ↔ critical {e}≤u))",
        f"(∀ u : ℝ, 2≤u → ((∃! a, Solution u {e} a) ↔ critical {e}<u))",
        f"(critical {e} ∈ Ioc 2 {R(r['sufficient_above'])})",
    ]
    proofs = [
        "integer positive small",
        f"window positive small (by norm_num) {lo} {hi} (by norm_num [low]) (by norm_num) (by norm_num [high])",
        "fun _ h => realThreshold h positive small",
        "fun _ h => smoothThreshold h positive small",
        "by simpa only [show (1:ℝ)+7*(16+"
        + e
        + "^2)/60="
        + R(r["sufficient_above"])
        + " by norm_num] using criticalRange positive small",
    ]
    if Q(r["rate"]) == 1:
        claims.append(f"(¬∃ a, Match {n} {e} a)")
        proofs.append("unitImpossible positive")
        return declarations, claims, proofs
    declarations.append(f"private theorem base : 2≤{n} := by norm_num")
    if r["status"] == "excluded":
        claims.append(f"(¬∃ a, a≤{d} ∧ Match {n} {e} a)")
        proofs.append("ruledOut base positive small (by norm_num [low,min_def])")
    else:
        left, right = map(R, r["mu_if_matched"])
        claims.append(f"(∀ a, a≤{d} → Match {n} {e} a → a ∈ Icc {left} {right})")
        proofs.append(
            f"by have h := closedBox base positive small {d}; norm_num [low, high, min_def] at h ⊢; exact h"
        )
        if r["status"] == "certified":
            claims.append(f"(∃! a, a≤{d} ∧ Solution {n} {e} a)")
            proofs.append("guarantee base positive small (by norm_num) (by norm_num [high])")
    return declarations, claims, proofs


def box(name, b, r, strict, main):
    s = str(strict).lower()
    vector = ",".join(R(t) for row in b for t in row)
    declarations = [
        f"def {name} : Bounds := ⟨{vector}⟩",
        f"private theorem {name}Ok : Good {name} := by norm_num [Good,{name}]",
    ]
    claims = []
    proofs = []
    rows = (("Possible", "possible", "easy"), ("Guaranteed", "guaranteed", "hard"))
    for pred, key, cut in rows:
        v = R(r[key + "_cut"])
        k = r["first_" + key]
        p = name + pred
        target = f"{pred} {name} {s}"
        statement = f"∀ n : ℝ, 2≤n → ({target} n ↔ Pass {s} {v} n)"
        declarations.append(f"""theorem {p} : {statement} := by
  intro n h
  rw [{key} {name}Ok h, show {cut} {name}={v} by norm_num [{cut},{name}]]""")
        claims.extend(["(" + statement + ")", f"First ({target}) {k}"])
        proofs.extend([p, f"first _ {p} (by decide) (by norm_num [Pass]) (by norm_num [Pass])"])
        if main:
            x = R(r["rate"])
            passes = r["status"] == "guaranteed" or (
                key == "possible" and r["status"] == "possible"
            )
            claims.append("(" + ("" if passes else "¬ ") + target + " " + x + ")")
            proofs.append(f"by rw [{p} _ (by norm_num)]; norm_num [Pass]")
    return declarations, claims, proofs


def moments(r):
    b, strict, _ = edges.parse(r["input"])
    pieces = box("model", b, r, strict, True)
    if r["halvings"]:
        for (axis, _, boxes), option in zip(edges.halves(b), r["halvings"], strict=True):
            for j, (child, row) in enumerate(zip(boxes, option["outcomes"], strict=True)):
                triple = box("part" + axis.upper() + str(j), child, row, strict, False)
                for current, new in zip(pieces, triple, strict=True):
                    current.extend(new)
    return pieces


def enclosure(r):
    e, n = R(r["epsilon"]), R(r["rate"])
    vector = ",".join(R(t) for row in r["normalized_box"] for t in row)
    x, y = map(R, r["critical_interval"])
    declarations = [
        f"def model : Bounds := ⟨{vector}⟩",
        "private theorem good : Good model := by norm_num [Good,model]",
        f"private theorem positive : 0<{e} := by norm_num",
        f"private theorem small : {e}≤1 := by norm_num",
        f"private theorem leftEnd : easy model={x} := by norm_num [easy,model]",
        f"private theorem rightEnd : hard model={y} := by norm_num [hard,model]",
    ]
    claims = [
        f"(Measured {e} model → critical {e} ∈ Icc {x} {y})",
        f"(∀ n : ℝ, 2≤n → ((∃! a, Match n {e} a) ↔ critical {e}≤n))",
        f"(∀ n : ℝ, 2≤n → ((∃! a, Solution n {e} a) ↔ critical {e}<n))",
    ]
    proofs = [
        "fun h => by rw [←leftEnd,←rightEnd]; exact fence positive small good h",
        "fun _ h => realThreshold h positive small",
        "fun _ h => smoothThreshold h positive small",
    ]
    if r["status"] == "below":
        claims.append(f"(Measured {e} model → ¬∃ a, Match {n} {e} a)")
        proofs.append(
            "fun h => belowFence positive small good h (by norm_num) (by rw [leftEnd]; norm_num)"
        )
    elif r["status"] == "above":
        claims.append(f"(Measured {e} model → ∃! a, Solution {n} {e} a)")
        proofs.append("fun h => aboveFence positive small good h (by rw [rightEnd]; norm_num)")
    else:
        claims.append(f"({n} ∈ Icc {x} {y})")
        proofs.append("by constructor <;> norm_num")
    return declarations, claims, proofs


def certificate(r):
    edges.audit(r)
    parts, claims, proofs = {"wave": wave, "moments": moments, "enclose": enclosure}[
        r["input"]["mode"]
    ](r)
    header = """import PhysicsCAS.Edges

noncomputable section
namespace Generated
open Beam.Edge Beam.Edge.Schedule Set
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000"""
    statement = "theorem constraints :\n    " + " ∧\n    ".join(claims) + " :=\n  " + packed(proofs)
    end = "end Generated\n\n#print axioms Generated.constraints\n" + "".join(
        f"#print axioms {s}\n" for s in LEMMAS
    )
    return "\n\n".join([header, *parts, statement, end])
