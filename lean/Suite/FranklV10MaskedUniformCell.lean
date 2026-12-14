import Suite.FranklV10MaskedUniformThreshold

namespace FranklV10MaskedUniformCell
open Set MeasureTheory FranklV10MaskedUniformThreshold FranklV10MaskedThreshold
noncomputable section

def compareCell (x b : ℝ) (u v : Bool) : Set ℝ :=
  (if u then Iic x else Ioi x)∩(if v then Iic b else Ioi b)

/-- The actual Lebesgue volume of each of the four shared-uniform
outcomes equals the exact finite coupling table used in the proof. -/
theorem continuous_cell_exact {x b : ℝ} (hx : 0≤x) (hx' : x≤1) (hb : 0≤b) (hb' : b≤1)
    (u v : Bool) :
    unitUniform (compareCell x b u v)=ENNReal.ofReal (thresholdCell x b u v) := by
  cases u <;> cases v
  · have he : compareCell x b false false = (Iic (max x b))ᶜ := by
      ext t
      simp [compareCell,max_lt_iff,not_le]
    rw [he,measure_compl measurableSet_Iic (measure_ne_top _ _),measure_univ,
      unitUniform_le_fraction (le_trans hx (le_max_left _ _)) (max_le hx' hb')]
    change 1-ENNReal.ofReal (max x b)=ENNReal.ofReal (1-max x b)
    rw [ENNReal.ofReal_sub _ (le_trans hx (le_max_left _ _)),ENNReal.ofReal_one]
  · have he : compareCell x b false true=Ioc x b := by
      ext t
      simp [compareCell]
    rw [he,unitUniform_excess hb' hx]
    rfl
  · have he : compareCell x b true false=Ioc b x := by
      ext t
      simp [compareCell,and_comm]
    rw [he,unitUniform_excess hx' hb]
    rfl
  · have he : compareCell x b true true=Iic (min x b) := by
      ext t
      simp [compareCell,le_min_iff]
    rw [he,unitUniform_le_fraction (le_min hx hb) (le_trans (min_le_left _ _) hx')]
    rfl

end
end FranklV10MaskedUniformCell
#print axioms FranklV10MaskedUniformCell.continuous_cell_exact
