import Suite.FranklV22YZS7NormalizedCells
import Suite.FranklV22YZS7Tails
import Suite.FranklV22YZS12GateUpper
namespace FranklV22YZS7BaselineAll
open Real Set Finset FranklV22YZS7NormalizedCells FranklV22YZS7Ledger
open FranklV22YZS7Projection
open FranklV22YZS7Ray80 (t om)
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave FranklV22ShiftRatLog
open FranklV22YZE2SimpleDebit FranklV22YZS7Tails
open FranklV22YZS12GateOptimizer FranklV22YZS12GateUpper FranklV22YZActualSecondPlane
open scoped BigOperators
noncomputable def score (j : ℕ) (x : ℝ) :=
  ((d₁ ((j:ℚ)/80):ℚ):ℝ)*anchorProjection x (t:ℝ)+
  ((d₂ ((j:ℚ)/80):ℚ):ℝ)*orthogonalResidual x (t:ℝ)
theorem rational_dirs_unit (z : ℚ) : (d₁ z:ℝ)^2+(d₂ z:ℝ)^2=1 := by
  unfold d₁ d₂
  push_cast
  have Z : 1+(z:ℝ)^2 ≠ 0 := by positivity
  field_simp
  ring
theorem actual_baseline_all_rates (j : ℕ) (hJ : j∈officialBaseline) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    score j x≤sqrt (om:ℝ)*g x := by
  have unit := rational_dirs_unit ((j:ℚ)/80)
  have fB : score j x≤f x := proj_le_f x _ _ hx unit
  have O : 0<sqrt (om:ℝ) := sqrt_pos.2 (by norm_num [om])
  by_cases H : x≤0.05
  · have vL : (2.75:ℝ)≤log 20 := by
      have A := (directed_log 20 (by norm_num) (by decide +kernel)).1
      have B : ((2.75:ℚ):ℝ)≤(lower 20:ℝ) :=
        Rat.cast_le.mpr (by decide +kernel : (2.75:ℚ)≤lower 20)
      norm_num at A B ⊢
      exact B.trans A
    have C : 1/sqrt (om:ℝ)≤1*sqrt (2*(2.75:ℝ))+0*2.75+0 := by
      apply (div_le_iff₀ O).2
      simp only [one_mul,zero_mul,add_zero]
      rw [mul_comm,←sqrt_mul (by norm_num [om])]
      exact le_sqrt_of_sq_le (by norm_num [om])
    have W := actual_low_end_f 2.75 1 0 0 vL (by norm_num) (by norm_num) le_rfl C x ⟨hx.1,H⟩
    exact fB.trans (by simpa only [one_mul,zero_mul,add_zero] using W)
  · by_cases J : x≤0.993
    · have OK := (List.all_eq_true.mp exact_all_baseline_ray_cells) j hJ
      have W := intervalCheck_sound _ _ (fun l r c y hy =>
        normalizedCell_sound _ _ _ _ _ l r c unit y hy) 28 0.05 0.993 OK x
        (by push_cast; exact ⟨le_of_not_ge H,J⟩)
      simpa [score] using W
    · have X := FranklV22YZS7HighMass.actual_high_band x ⟨le_of_not_ge J,hx.2⟩
      change (1/sqrt (om:ℝ))*f x≤0.80*g x at X
      rw [one_div,inv_mul_eq_div] at X
      have Y := (div_le_iff₀ O).1 X
      exact fB.trans (Y.trans (by
        have T : (0.80:ℝ)*g x≤g x := mul_le_of_le_one_left (sqrt_nonneg _) (by norm_num)
        calc
          (0.80*g x)*sqrt (om:ℝ)≤g x*sqrt (om:ℝ) := mul_le_mul_of_nonneg_right T O.le
          _ = _ := by ring))
theorem actual_all_baseline_weighted {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (j : ℕ) (hJ : j∈officialBaseline) (w x : I→ℝ) (tr : I→C)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    (∑ i,w i*score j (x i))≤sqrt (om:ℝ)*sqrt (actualWeightedOptimizer w x tr) := by
  have C := sum_le_sum (fun i (_ : i∈(univ : Finset I)) =>
    mul_le_mul_of_nonneg_left (actual_baseline_all_rates j hJ (x i) (hx i)) (hw i))
  simp_rw [mul_left_comm (w _) (sqrt (om:ℝ)),←mul_sum] at C
  have B := original_weighted_gate w x tr hw hW hx 0
  simp only [gAbove,gBelow,aAbove,WAvg,fun i=>(hx i).1,if_true,mul_zero,sum_const_zero,
    zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero] at B
  exact C.trans (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le B) (sqrt_nonneg _))
#print axioms actual_baseline_all_rates
#print axioms actual_all_baseline_weighted
end FranklV22YZS7BaselineAll
