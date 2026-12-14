import Suite.PrattV40QuantitativeCrossMarks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

theorem source_extra_mark_charge {I : Type*}
    (U : Finset I) (a p w : I → ℝ) (nmax X : ℝ)
    (hn : 0 < nmax) (hX : ∑ i ∈ U,w i ≤ X)
    (h : ∀ i ∈ U, 0 < a i ∧ a i ≤ nmax ∧ p i ≤ 2*a i ∧ 0 ≤ w i) :
    (∑ i ∈ U,p i * w i / Real.exp ((93/100)*Real.log (a i))) ≤
      2*Real.exp ((7/100)*Real.log nmax)*X := by
  calc
    _ ≤ ∑ i ∈ U, (2*Real.exp ((7/100)*Real.log nmax))*w i := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨ha,haM,hp,hw⟩ := h i hi
      have hExp : a i / Real.exp ((93/100)*Real.log (a i)) =
          Real.exp ((7/100)*Real.log (a i)) := by
        calc
          _ = Real.exp (Real.log (a i) - (93/100)*Real.log (a i)) := by
            rw [Real.exp_sub,Real.exp_log ha]
          _ = _ := by congr 1; ring
      have hmono : Real.exp ((7/100)*Real.log (a i)) ≤
          Real.exp ((7/100)*Real.log nmax) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.log_le_log ha haM) (by norm_num))
      calc
        _ ≤ (2*a i*w i)/Real.exp ((93/100)*Real.log (a i)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp hw) (by positivity)
        _ = (2*(a i/Real.exp ((93/100)*Real.log (a i))))*w i := by ring
        _ ≤ _ := by
          rw [hExp]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by norm_num)) hw
    _ = _ * ∑ i ∈ U,w i := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)

/-- The variable-clock cross-mark total really fits the source
n_i^0.14 cutoff, using the .0025 exponent slack explicitly. -/
theorem source_extra_mark_fits_factorial_exponent :
    ∀ᶠ n : ℝ in atTop, ∀ (nk ni : ℝ),
      n ≤ ni → 0 < nk → Real.log nk ≤ (5/4)*Real.log n →
      2*Real.exp ((7/100)*Real.log nk)*Real.exp ((5/100)*Real.log n) ≤
        Real.exp ((14/100)*Real.log ni) := by
  have hLg := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (400:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ),hLg] with n hn hLg
  intro nk ni hni hnk hlog
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  rw [← Real.exp_log (by norm_num : 0 < (2:ℝ)),← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [Real.log_le_log (by linarith : 0 < n) hni])

#print axioms source_extra_mark_charge
#print axioms source_extra_mark_fits_factorial_exponent
end
end QuantitativePratt
