import Suite.PrattV40QuantitativeActualProfileScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt
open Filter
open scoped BigOperators
noncomputable section

/-- One earlier/later group's residual bad crossed pairs, using the
source pointwise two-residue probability and its actual neighbor cap. -/
theorem multi_bad_pair_group_charge {α β : Type*} (B : Finset (α × β))
    (f : α × β → ℝ) (n na ni C : ℝ)
    (hn : 0 < n) (hna : n ≤ na) (hni : 0 < ni) (hC : 0 ≤ C)
    (hCard : (B.card:ℝ) ≤ 2*ni*Real.exp ((93/100)*Real.log na))
    (hMass : ∀ e ∈ B, f e ≤ C*Real.exp ((4/100)*Real.log n)/(na*ni)) :
    (∑ e ∈ B, f e) ≤ 2*C*Real.exp ((-3/100)*Real.log n) := by
  have ha : 0 < na := hn.trans_le hna
  calc
    _ ≤ ∑ _e ∈ B, C*Real.exp ((4/100)*Real.log n)/(na*ni) :=
      Finset.sum_le_sum hMass
    _ = (B.card:ℝ)*(C*Real.exp ((4/100)*Real.log n)/(na*ni)) := by
      simp [nsmul_eq_mul]
    _ ≤ (2*ni*Real.exp ((93/100)*Real.log na))*
          (C*Real.exp ((4/100)*Real.log n)/(na*ni)) :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = 2*C*(Real.exp ((4/100)*Real.log n)*Real.exp ((-7/100)*Real.log na)) := by
      have he : Real.exp ((93/100)*Real.log na) =
          na * Real.exp ((-7/100)*Real.log na) := by
        calc
          _ = Real.exp (Real.log na + (-7/100)*Real.log na) := by congr 1; ring
          _ = _ := by rw [Real.exp_add,Real.exp_log ha]
      conv_lhs => rw [he]
      field_simp <;> ring
    _ ≤ 2*C*Real.exp ((-3/100)*Real.log n) := by
      rw [← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      linarith [Real.log_le_log hn hna]

/-- Union over the at most logarithmically many groups and observation
times: the manuscript's crossed bad contribution tends to zero. -/
theorem multi_bad_pair_all_times_vanish (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℝ in atTop,
      2*C*(Real.log n)^4*Real.exp ((-3/100)*Real.log n) ≤ δ := by
  have hpow := (isLittleO_log_rpow_atTop (r := (3/400 : ℝ)) (by norm_num)).bound
    (show 0 < min 1 (δ/(2*(C+1))) by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),hpow] with n hn hsmall
  let a := min 1 (δ/(2*(C+1)))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha2 : a ≤ δ/(2*(C+1)) := min_le_right _ _
  rw [Real.norm_of_nonneg (Real.log_nonneg hn),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ n) _)] at hsmall
  have hr : (Real.log n)^4 ≤ (a * n^(3/400:ℝ))^4 :=
    pow_le_pow_left₀ (Real.log_nonneg hn) hsmall _
  have ht : a^4 ≤ a := by
    calc
      _ ≤ a^1 := pow_le_pow_of_le_one ha ha1 (by decide)
      _ = _ := pow_one _
  have hcancel : (n^(3/400:ℝ))^4*Real.exp ((-3/100)*Real.log n) = 1 := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < n), ← Real.exp_nat_mul, ← Real.exp_add]
    rw [show (4:ℕ)* (Real.log n * (3/400:ℝ)) + (-3/100)*Real.log n = 0 by push_cast; ring,
      Real.exp_zero]
  calc
    _ ≤ 2*C*(a*n^(3/400:ℝ))^4*Real.exp ((-3/100)*Real.log n) := by gcongr
    _ = 2*C*a^4 := by rw [mul_pow, mul_assoc (2*C), mul_assoc (a^4), hcancel, mul_one]
    _ ≤ 2*(C+1)*a := by gcongr <;> linarith
    _ ≤ _ := by
      have hc : 0 < 2*(C+1) := by positivity
      simpa only [mul_comm] using (le_div_iff₀ hc).mp ha2

#print axioms multi_bad_pair_group_charge
#print axioms multi_bad_pair_all_times_vanish
end
end QuantitativePratt
