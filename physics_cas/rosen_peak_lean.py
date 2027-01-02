"""Proof of an exact algebraic optimum after finding a gap crossing."""

from fractions import Fraction as Q

from .compare_lean import witness
from .rosen_plan import diff
from .synthesis_lean import _real as R


def signed(writer, gap, ids, data, l, r, sign):
    from .rosen_lean import derivative, expr
    from .rosen_lean import diff as d

    i, j = ids
    a, b = writer.names0[i], writer.names0[j]
    poly = diff(*[list(map(Q, writer.r["curves"][k])) for k in ids])
    method = "strictMonoOn_of_deriv_pos" if sign == 1 else "strictAntiOn_of_deriv_neg"
    cls = "StrictMonoOn" if sign == 1 else "StrictAntiOn"
    neg = "-" if sign < 0 else ""
    tag = "  apply neg_pos.mp\n" if sign < 0 else ""
    y = witness([sign * Q(v) for v in data], l, r)
    return f"""def {gap} (x : ℝ) := {a} x - {b} x

private theorem mono{gap} : {cls} {gap} (Set.Icc {R(l)} {R(r)}) := by
  refine {method} (convex_Icc _ _) (by unfold {gap} {a} {b}; fun_prop) ?_
  intro x hx
  have t : x ∈ Set.Icc {R(l)} {R(r)} := interior_subset hx
  have hl : 0 ≤ x-{R(l)} := sub_nonneg.mpr t.1
  have hr : 0 ≤ {R(r)}-x := sub_nonneg.mpr t.2
  have der : HasDerivAt {gap} ({expr(d(poly))}) x := by
    rw [show {gap}=(fun x : ℝ => {expr(poly)}) by funext x; unfold {gap} {a} {b}; ring]
    convert {derivative(poly)} using 1
    ring
  rw [der.deriv]
{tag}  rw [show {neg}({expr(d(poly))}) = {y} by ring]
  positivity"""


def peak(writer, c):
    l, r = map(Q, c["bracket"])
    a, b = map(R, writer.s["range"])
    x = R(writer.s["x"])
    cap = Q(c["cap"])
    lower = R(writer.s["lower"])
    for key, name, sign, vals in zip(
        ("rising", "falling"), ("rise", "fall"), (1, -1), c["derivatives"], strict=True
    ):
        writer.lines.append(signed(writer, name, c[key], vals, l, r, sign))
    i, j, k = c["order"]
    A, B, C = [writer.names0[v] for v in (i, j, k)]
    cls = "rw [min_comm]\n    " if c["rising"][0] != i else ""
    # Normalize the three absolute differences, then put the two nested
    # minima into the same order as score. No dependence on input order.
    ordered = ""
    gaps = []
    for v, w in ((i, j), (i, k), (j, k)):
        if v > w:
            ordered += f"rw [abs_sub_comm (curve{v} x) (curve{w} x)] at eq\n    "
        gaps.append(writer.pairs.index(tuple(sorted((v, w)))))
    for pos in (0, 1, 0):
        a0, b0 = gaps[pos : pos + 2]
        if a0 > b0:
            rule = "min_left_comm" if pos == 0 else "min_comm"
            ordered += f"rw [{rule} ({writer.gaps[a0]}) ({writer.gaps[b0]})] at eq\n    "
            gaps[pos : pos + 2] = [b0, a0]
    for t, pieces in enumerate(c["exterior"]):
        writer.cover(pieces, f"bound{t}", cap)
    if c["rising"][0] == i:
        f, g = "hrise", "hfall"
    else:
        f, g = "hfall", "hrise"
    proof = f"""  apply isolatedPeak (x:={x}) (by norm_num) (by norm_num)
    (by constructor <;> norm_num)
    (by unfold rise curve0 curve1 curve2; fun_prop)
    (by unfold fall curve0 curve1 curve2; fun_prop) monorise monofall
    (by norm_num [rise,fall,curve0,curve1,curve2])
    (by norm_num [rise,fall,curve0,curve1,curve2])
  · intro x hx
    have hrise : 0<rise x := lt_of_lt_of_le
      (by norm_num [rise,curve0,curve1,curve2] : 0<rise {R(l)})
      (monorise.monotoneOn ⟨le_rfl,by norm_num⟩ hx hx.1)
    have hfall : 0<fall x := lt_of_lt_of_le
      (by norm_num [fall,curve0,curve1,curve2] : 0<fall {R(r)})
      (monofall.antitoneOn hx ⟨by norm_num,le_rfl⟩ hx.2)
    {cls}have eq := adjacent ({A} x) ({B} x) ({C} x) {f} {g}
    {ordered}exact eq
  · intro y hy h
    have t : score y ≤ {R(cap)} := h.elim (bound0 y hy.1) (fun p => bound1 y p hy.2)
    exact lt_of_le_of_lt t (lt_of_lt_of_le (by norm_num : {R(cap)} < {lower}) point.2.2)"""
    # Each difference uses two of the three curves.
    for name, ids in (("rise", c["rising"]), ("fall", c["falling"])):
        proof = proof.replace(
            f"unfold {name} curve0 curve1 curve2", f"unfold {name} curve{ids[0]} curve{ids[1]}"
        )
    claim = f"""∃ z ∈ Set.Ioo {R(l)} {R(r)}, z ∈ Set.Ioo {a} {b} ∧
    rise z=fall z ∧ score z=rise z ∧
    (∀ t ∈ Set.Icc {R(l)} {R(r)}, rise t=fall t → t=z) ∧
    ∀ t ∈ Set.Icc {a} {b}, t≠z → score t<score z"""
    writer.theorem("best", claim, proof)
