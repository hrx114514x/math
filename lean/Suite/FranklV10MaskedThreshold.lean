import Suite.FranklV10MaskedRandomOrder

namespace FranklV10MaskedThreshold
open Finset
noncomputable section

/-- Exact shared-uniform coupling table for two thresholds; this also
provides a four-outcome sequential Markov kernel with no integration. -/
def thresholdCell (x b : ℝ) : Bool→Bool→ℝ
  | true, true => min x b
  | true, false => max (x-b) 0
  | false, true => max (b-x) 0
  | false, false => 1-max x b

theorem thresholdCell_nonneg {x b : ℝ} (hx₀ : 0≤x) (hx₁ : x≤1) (hb₀ : 0≤b) (hb₁ : b≤1)
    (u v : Bool) : 0≤thresholdCell x b u v := by
  cases u <;> cases v
  · exact sub_nonneg.mpr (max_le hx₁ hb₁)
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact le_min hx₀ hb₀

theorem thresholdCell_left (x b : ℝ) (u : Bool) :
    thresholdCell x b u false+thresholdCell x b u true=(if u then x else 1-x) := by
  cases u <;> by_cases h : x≤b
  · simp [thresholdCell,max_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  · have hh : b≤x := le_of_not_ge h
    simp [thresholdCell,max_eq_left hh,max_eq_right (sub_nonpos.mpr hh)]
  · simp [thresholdCell,min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
  · have hh : b≤x := le_of_not_ge h
    simp [thresholdCell,min_eq_right hh,max_eq_left (sub_nonneg.mpr hh)]

theorem thresholdCell_right (x b : ℝ) (v : Bool) :
    thresholdCell x b false v+thresholdCell x b true v=(if v then b else 1-b) := by
  cases v <;> by_cases h : x≤b
  · simp [thresholdCell,max_eq_right h,max_eq_right (sub_nonpos.mpr h)]
  · have hh : b≤x := le_of_not_ge h
    simp [thresholdCell,max_eq_left hh,max_eq_left (sub_nonneg.mpr hh)]
  · simp [thresholdCell,min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
  · have hh : b≤x := le_of_not_ge h
    simp [thresholdCell,min_eq_right hh,max_eq_right (sub_nonpos.mpr hh)]

theorem thresholdCell_sum_left (x b : ℝ) (u : Bool) :
    (∑ v : Bool,thresholdCell x b u v)=(if u then x else 1-x) := by
  rw [Fintype.sum_bool,add_comm,thresholdCell_left]

theorem thresholdCell_sum_right (x b : ℝ) (v : Bool) :
    (∑ u : Bool,thresholdCell x b u v)=(if v then b else 1-b) := by
  rw [Fintype.sum_bool,add_comm,thresholdCell_right]

theorem thresholdCell_sum (x b : ℝ) :
    (∑ u : Bool,∑ v : Bool,thresholdCell x b u v)=1 := by
  simp_rw [thresholdCell_sum_left]
  simp [Fintype.sum_bool]

/-- The exact expected excess indicator in the shared-threshold coupling. -/
theorem threshold_excess (x b : ℝ) :
    thresholdCell x b true false=max (x-b) 0 := rfl

end
end FranklV10MaskedThreshold
#print axioms FranklV10MaskedThreshold.thresholdCell_left
#print axioms FranklV10MaskedThreshold.thresholdCell_right
#print axioms FranklV10MaskedThreshold.thresholdCell_sum
