"""Specialise two machine-found algebraic certificates to the physical theorem."""

from .ceiling_lean import polynomial
from .ratio_lean import Writer
from .tradeoff_margin import penalty
from .tradeoff_problem import unpack


def bound(r):
    win = r["winner"]
    penalty_result = r["penalty"]
    good = penalty_result["accepted"]
    n = good["coefficient"]
    p = penalty(n)
    w = Writer({"input": {"mode": "model", "bounds": [104, 104], "step": 1}})
    w.node("Root", good["report"]["tree"], p.pull(p.start))
    parts = ["namespace PriceProof", "".join(w.lines), "end PriceProof\n"]
    parts.append(f"""theorem edge : GaugeCurve.Edge := by
  intro x0 x1 x2 x3 h0 h1 h2 h3
  rw [← sub_pos, show
      GaugeCurve.bot x0 x1 x2 x3 * GaugeCurve.head (GaugeCurve.total x0 x1 x2 x3) x3 -
      GaugeCurve.top x0 x1 x2 x3 * GaugeCurve.base (GaugeCurve.total x0 x1 x2 x3) x3 =
      {polynomial(unpack(win["difference"]))} by
    unfold GaugeCurve.top GaugeCurve.bot GaugeCurve.head GaugeCurve.base
      GaugeCurve.total GaugeCurve.slope GaugeCurve.amp
    ring]
  positivity
""")
    a, b, c = p.prices
    parts.append(f"""theorem price : GaugeCurve.Price {n} := by
  intro h p z e hh hp hz he hf hg
  by_contra! bad
  let r := {p.start}*e-({a}*h+{b}*p+{c}*z)
  have hr : 0≤r := by
    unfold GaugeCurve.total GaugeCurve.slope at bad
    unfold r
    linarith
  have ok := PriceProof.checkRoot h p z r hh hp hz hr
  have u : PriceProof.fRoot h p z r = PlaneLimit.cubic h p z e := by
    unfold PriceProof.fRoot r PlaneLimit.cubic
    ring
  have v : PriceProof.gRoot h p z r = Ratio.secondCost h p z e := by
    unfold PriceProof.gRoot r Ratio.secondCost PlaneLimit.cubic
    ring
  rw [u,v] at ok
  exact ok.elim (not_le.mpr hf) (not_le.mpr hg)
""")
    bad = penalty_result["rejected"]
    h, p, z, e = bad["report"]["at"]
    xs = f"{h} {p} {z} ({e} : ℝ)"
    parts.append(f"""theorem sharpInteger : ∀ c : ℝ, c ≤ {bad["coefficient"]} → ¬ GaugeCurve.Price c := by
  intro c hc hm
  have f : PlaneLimit.cubic {xs} < 0 := by norm_num [PlaneLimit.cubic]
  have g : Ratio.secondCost {xs} < 0 := by norm_num [Ratio.secondCost,PlaneLimit.cubic]
  have t := hm {xs} (by norm_num) (by norm_num) (by norm_num) (by norm_num) f g
  norm_num [GaugeCurve.total,GaugeCurve.slope] at t
  linarith
""")
    claim = """∀ (v : ScaleOrbit.Point) (a c : ℝ), LeadingFields.Periods v →
    0 ≤ c → 0 < Ceiling.energy v a c →
    (LeadingFields.Minimum (OddLattice.grid a) c v → Tradeoff.Result v a c) ∧
    (v.b=0 → LeadingFields.Slice (OddLattice.grid a) c v → Tradeoff.Result v a c)"""
    parts.append(f"""theorem physical : {claim} := by
  intro v a c hp hc he
  exact ⟨fun m => Tradeoff.fromSign edge price hp hc m he,
    fun b m => Tradeoff.fromSlice edge price hp hc b m he⟩
""")
    return "\n".join(parts), [
        ("edge", "GaugeCurve.Edge"),
        ("price", f"GaugeCurve.Price {n}"),
        ("sharpInteger", f"∀ c : ℝ, c ≤ {bad['coefficient']} → ¬ GaugeCurve.Price c"),
        ("physical", claim),
    ]
