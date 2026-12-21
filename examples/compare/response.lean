-- Closed-interval positivity and disjoint readout bounds.
-- Deriving these profiles and minimizing the number of readings are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false

private theorem reading0 : ∀ (x : ℝ) (hl : (3 : ℝ) ≤ x) (hr : x ≤ (7 : ℝ)),
    0 < ((-1 : ℝ) * x^4 + (100 : ℝ) * x^2 + (-200 : ℝ) * x^1 + (100 : ℝ)) ∧
    0 < ((100 : ℝ) * x^2) ∧
    0 < ((1 : ℝ)) ∧
    0 < ((1 : ℝ) * x^2) ∧
    0 < ((1 : ℝ) * x^4) ∧
    0 < ((1 : ℝ) * x^1) ∧
    ((1 : ℝ)) / ((4 : ℝ)) < (31/100 : ℝ) - (1/20 : ℝ) ∧
    (31/100 : ℝ) + (1/20 : ℝ) < ((37 : ℝ)) / ((100 : ℝ)) := by
  intro x hl hr
  have ha : 0 ≤ x - (3 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ (7 : ℝ) - x := sub_nonneg.mpr hr
  have hp0 : 0 < ((-1 : ℝ) * x^4 + (100 : ℝ) * x^2 + (-200 : ℝ) * x^1 + (100 : ℝ)) := by
    rw [show ((-1 : ℝ) * x^4 + (100 : ℝ) * x^2 + (-200 : ℝ) * x^1 + (100 : ℝ)) = (319 : ℝ) + (73/16 : ℝ) * (x - (3 : ℝ))^1 * ((7 : ℝ) - x)^3 + (265/16 : ℝ) * (x - (3 : ℝ))^2 * ((7 : ℝ) - x)^2 + (263/16 : ℝ) * (x - (3 : ℝ))^3 * ((7 : ℝ) - x)^1 + (55/16 : ℝ) * (x - (3 : ℝ))^4 by ring]
    positivity
  have hp1 : 0 < ((100 : ℝ) * x^2) := by
    rw [show ((100 : ℝ) * x^2) = (900 : ℝ) + (150 : ℝ) * (x - (3 : ℝ))^1 * ((7 : ℝ) - x)^1 + (250 : ℝ) * (x - (3 : ℝ))^2 by ring]
    positivity
  have hp2 : 0 < ((1 : ℝ)) := by
    norm_num
  have hp3 : 0 < ((1 : ℝ) * x^2) := by
    rw [show ((1 : ℝ) * x^2) = (9 : ℝ) + (3/2 : ℝ) * (x - (3 : ℝ))^1 * ((7 : ℝ) - x)^1 + (5/2 : ℝ) * (x - (3 : ℝ))^2 by ring]
    positivity
  have hp4 : 0 < ((1 : ℝ) * x^4) := by
    rw [show ((1 : ℝ) * x^4) = (81 : ℝ) + (27/16 : ℝ) * (x - (3 : ℝ))^1 * ((7 : ℝ) - x)^3 + (135/16 : ℝ) * (x - (3 : ℝ))^2 * ((7 : ℝ) - x)^2 + (237/16 : ℝ) * (x - (3 : ℝ))^3 * ((7 : ℝ) - x)^1 + (145/16 : ℝ) * (x - (3 : ℝ))^4 by ring]
    positivity
  have hp5 : 0 < ((1 : ℝ) * x^1) := by
    rw [show ((1 : ℝ) * x^1) = (3 : ℝ) + (1 : ℝ) * (x - (3 : ℝ))^1 by ring]
    positivity
  have hp6 : 0 < ((4 : ℝ)) := by
    norm_num
  have hp7 : 0 < ((1/25 : ℝ)) := by
    norm_num
  have hp8 : 0 < ((100 : ℝ)) := by
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hp0
  · exact hp1
  · exact hp2
  · exact hp3
  · exact hp4
  · exact hp5
  · apply (div_lt_iff₀ hp6).mpr
    linarith only [hp7]
  · apply (lt_div_iff₀ hp8).mpr
    linarith only [hp2]

private theorem reading1 : ∀ (x : ℝ) (hl : (19/16 : ℝ) ≤ x) (hr : x ≤ (97/80 : ℝ)),
    0 < ((-1 : ℝ) * x^4 + (100 : ℝ) * x^2 + (-200 : ℝ) * x^1 + (100 : ℝ)) ∧
    0 < ((100 : ℝ) * x^2) ∧
    0 < ((1 : ℝ)) ∧
    0 < ((1 : ℝ) * x^2) ∧
    0 < ((1 : ℝ) * x^4) ∧
    0 < ((1 : ℝ) * x^1) ∧
    ((1 : ℝ)) / ((4 : ℝ)) < (31/100 : ℝ) - (1/20 : ℝ) ∧
    (31/100 : ℝ) + (1/20 : ℝ) < ((37 : ℝ)) / ((100 : ℝ)) ∧
    ((1 : ℝ)) / ((4 : ℝ)) < (133/432 : ℝ) - (1/20 : ℝ) ∧
    (133/432 : ℝ) + (1/20 : ℝ) < ((25 : ℝ) * x^4 + (24 : ℝ)) / ((100 : ℝ) * x^4) := by
  intro x hl hr
  have ha : 0 ≤ x - (19/16 : ℝ) := sub_nonneg.mpr hl
  have hb : 0 ≤ (97/80 : ℝ) - x := sub_nonneg.mpr hr
  have hp0 : 0 < ((-1 : ℝ) * x^4 + (100 : ℝ) * x^2 + (-200 : ℝ) * x^1 + (100 : ℝ)) := by
    rw [show ((-1 : ℝ) * x^4 + (100 : ℝ) * x^2 + (-200 : ℝ) * x^1 + (100 : ℝ)) = (100079/65536 : ℝ) + (3942625/2 : ℝ) * (x - (19/16 : ℝ))^1 * ((97/80 : ℝ) - x)^3 + (6060400 : ℝ) * (x - (19/16 : ℝ))^2 * ((97/80 : ℝ) - x)^2 + (12413345/2 : ℝ) * (x - (19/16 : ℝ))^3 * ((97/80 : ℝ) - x)^1 + (2117584 : ℝ) * (x - (19/16 : ℝ))^4 by ring]
    positivity
  have hp1 : 0 < ((100 : ℝ) * x^2) := by
    rw [show ((100 : ℝ) * x^2) = (9025/64 : ℝ) + (9500 : ℝ) * (x - (19/16 : ℝ))^1 * ((97/80 : ℝ) - x)^1 + (9600 : ℝ) * (x - (19/16 : ℝ))^2 by ring]
    positivity
  have hp2 : 0 < ((1 : ℝ)) := by
    norm_num
  have hp3 : 0 < ((1 : ℝ) * x^2) := by
    rw [show ((1 : ℝ) * x^2) = (361/256 : ℝ) + (95 : ℝ) * (x - (19/16 : ℝ))^1 * ((97/80 : ℝ) - x)^1 + (96 : ℝ) * (x - (19/16 : ℝ))^2 by ring]
    positivity
  have hp4 : 0 < ((1 : ℝ) * x^4) := by
    rw [show ((1 : ℝ) * x^4) = (130321/65536 : ℝ) + (857375/2 : ℝ) * (x - (19/16 : ℝ))^1 * ((97/80 : ℝ) - x)^3 + (1299600 : ℝ) * (x - (19/16 : ℝ))^2 * ((97/80 : ℝ) - x)^2 + (2626655/2 : ℝ) * (x - (19/16 : ℝ))^3 * ((97/80 : ℝ) - x)^1 + (442416 : ℝ) * (x - (19/16 : ℝ))^4 by ring]
    positivity
  have hp5 : 0 < ((1 : ℝ) * x^1) := by
    rw [show ((1 : ℝ) * x^1) = (19/16 : ℝ) + (1 : ℝ) * (x - (19/16 : ℝ))^1 by ring]
    positivity
  have hp6 : 0 < ((4 : ℝ)) := by
    norm_num
  have hp7 : 0 < ((1/25 : ℝ)) := by
    norm_num
  have hp8 : 0 < ((100 : ℝ)) := by
    norm_num
  have hp9 : 0 < ((17/540 : ℝ)) := by
    norm_num
  have hp10 : 0 < ((100 : ℝ) * x^4) := by
    rw [show ((100 : ℝ) * x^4) = (3258025/16384 : ℝ) + (42868750 : ℝ) * (x - (19/16 : ℝ))^1 * ((97/80 : ℝ) - x)^3 + (129960000 : ℝ) * (x - (19/16 : ℝ))^2 * ((97/80 : ℝ) - x)^2 + (131332750 : ℝ) * (x - (19/16 : ℝ))^3 * ((97/80 : ℝ) - x)^1 + (44241600 : ℝ) * (x - (19/16 : ℝ))^4 by ring]
    positivity
  have hp11 : 0 < ((-1165/108 : ℝ) * x^4 + (24 : ℝ)) := by
    rw [show ((-1165/108 : ℝ) * x^4 + (24 : ℝ)) = (606341527/884736000 : ℝ) + (42951220/9 : ℝ) * ((97/80 : ℝ) - x)^4 + (3124475245/216 : ℝ) * (x - (19/16 : ℝ))^1 * ((97/80 : ℝ) - x)^3 + (43845940/3 : ℝ) * (x - (19/16 : ℝ))^2 * ((97/80 : ℝ) - x)^2 + (1063264045/216 : ℝ) * (x - (19/16 : ℝ))^3 * ((97/80 : ℝ) - x)^1 by ring]
    positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hp0
  · exact hp1
  · exact hp2
  · exact hp3
  · exact hp4
  · exact hp5
  · apply (div_lt_iff₀ hp6).mpr
    linarith only [hp7]
  · apply (lt_div_iff₀ hp8).mpr
    linarith only [hp2]
  · apply (div_lt_iff₀ hp6).mpr
    linarith only [hp9]
  · apply (lt_div_iff₀ hp10).mpr
    linarith only [hp11]

theorem discrimination :
    (∀ (x : ℝ) (hl : (3 : ℝ) ≤ x) (hr : x ≤ (7 : ℝ)),
    0 < ((-1 : ℝ) * x^4 + (100 : ℝ) * x^2 + (-200 : ℝ) * x^1 + (100 : ℝ)) ∧
    0 < ((100 : ℝ) * x^2) ∧
    0 < ((1 : ℝ)) ∧
    0 < ((1 : ℝ) * x^2) ∧
    0 < ((1 : ℝ) * x^4) ∧
    0 < ((1 : ℝ) * x^1) ∧
    ((1 : ℝ)) / ((4 : ℝ)) < (31/100 : ℝ) - (1/20 : ℝ) ∧
    (31/100 : ℝ) + (1/20 : ℝ) < ((37 : ℝ)) / ((100 : ℝ))) ∧
    (∀ (x : ℝ) (hl : (19/16 : ℝ) ≤ x) (hr : x ≤ (97/80 : ℝ)),
    0 < ((-1 : ℝ) * x^4 + (100 : ℝ) * x^2 + (-200 : ℝ) * x^1 + (100 : ℝ)) ∧
    0 < ((100 : ℝ) * x^2) ∧
    0 < ((1 : ℝ)) ∧
    0 < ((1 : ℝ) * x^2) ∧
    0 < ((1 : ℝ) * x^4) ∧
    0 < ((1 : ℝ) * x^1) ∧
    ((1 : ℝ)) / ((4 : ℝ)) < (31/100 : ℝ) - (1/20 : ℝ) ∧
    (31/100 : ℝ) + (1/20 : ℝ) < ((37 : ℝ)) / ((100 : ℝ)) ∧
    ((1 : ℝ)) / ((4 : ℝ)) < (133/432 : ℝ) - (1/20 : ℝ) ∧
    (133/432 : ℝ) + (1/20 : ℝ) < ((25 : ℝ) * x^4 + (24 : ℝ)) / ((100 : ℝ) * x^4)) :=
  ⟨reading0, reading1⟩

end Generated
#print axioms Generated.discrimination
