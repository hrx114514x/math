import Suite.PrattResumeLabelCardWeightedCramerMain
import Suite.PrattResumeLabelWeightedCramerMain
import Suite.PrattResumeLabelModelTotientNormalization

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000

theorem pratt_label_valid_divisor_log_bounds_card (j : ℕ) (X d : ℕ) (hU : 0<Real.log (X:ℝ))
    (hd : d∈prattLabelValidDivisorsCard j X) :
    0<Real.log ((X:ℝ)/d) ∧ Real.log ((X:ℝ)/d)≤Real.log (X:ℝ) := by
  let U := Real.log (X:ℝ)
  let Q := (X:ℝ)/d
  have hdp : (0:ℝ)<d := by exact_mod_cast (show 0<d from (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1)
  have Hcut := (Finset.mem_filter.mp hd).2.2
  have HQ : Real.exp (Real.sqrt U)≤Q := by
    apply (le_div_iff₀ hdp).mpr
    have H := mul_le_mul_of_nonneg_left Hcut (Real.exp_pos (Real.sqrt U)).le
    change _≤Real.exp (Real.sqrt U)*((X:ℝ)*Real.exp (-Real.sqrt U)) at H
    rw [show Real.exp (Real.sqrt U)*((X:ℝ)*Real.exp (-Real.sqrt U))=
        (X:ℝ)*(Real.exp (Real.sqrt U)*Real.exp (-Real.sqrt U)) by ring,
      ←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at H
    exact H
  have hpQ : 0<Q := (Real.exp_pos _).trans_le HQ
  have Hlog := Real.log_le_log (Real.exp_pos _) HQ
  rw [Real.log_exp] at Hlog
  exact ⟨(Real.sqrt_pos.2 hU).trans_le Hlog,Real.log_le_log hpQ (div_le_self (Nat.cast_nonneg X)
    (by exact_mod_cast (show 0<d from (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1)))⟩

theorem pratt_label_divisor_budget_nonneg_card (j : ℕ) (X : ℕ) (W : ℕ→ℝ) (hU : 0<Real.log (X:ℝ)) :
    0≤prattLabelDivisorBudgetCard j X W := by
  apply Finset.sum_nonneg
  intro d hd
  exact div_nonneg (abs_nonneg _)
    (mul_nonneg (by positivity) (pratt_label_valid_divisor_log_bounds_card j X d hU hd).1.le)

theorem pratt_label_valid_totient_ratio_card (j : ℕ) (d : ℕ) (hd : 0<d) (hC : d.primeFactors.card≤j) :
    (d:ℝ)/(d.totient:ℝ)≤(2:ℝ)^j := by
  rw [←pratt_label_model_weight_eq_totient_ratio d hd]
  unfold prattLabelModelWeight
  have Hp (p : ℕ) (hp : p∈d.primeFactors) : (2:ℝ)≤p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  calc
    _ ≤ ∏ _p∈d.primeFactors,(2:ℝ) := Finset.prod_le_prod
      (fun p hp=>div_nonneg (by positivity) (by linarith only [Hp p hp]))
      (fun p hp=>(div_le_iff₀ (by linarith only [Hp p hp])).mpr (by linarith only [Hp p hp]))
    _ = (2:ℝ)^d.primeFactors.card := by simp
    _ ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) hC

/-- Absolute-divisor model weight controlled by the *refined* actual
s_d budget, so dividing the uniform log-prime estimate loses nothing. -/
theorem pratt_label_expectation_abs_budget_card (j : ℕ) (X : ℕ) (W : ℕ→ℝ) (hU : 0<Real.log (X:ℝ)) :
    prattLabelDivisorExpectationCard j X (fun d=>|W d|)≤
      ((2:ℝ)^j)*(X:ℝ)*Real.log (X:ℝ)*prattLabelDivisorBudgetCard j X W := by
  let U := Real.log (X:ℝ)
  let D := prattLabelValidDivisorsCard j X
  unfold prattLabelDivisorExpectationCard prattLabelDivisorBudgetCard
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  let s := Real.log ((X:ℝ)/d)
  have hs := pratt_label_valid_divisor_log_bounds_card j X d hU hd
  have hdp : 0<d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hθ : (0:ℝ)<d := by exact_mod_cast hdp
  have hdC := (Finset.mem_filter.mp hd).2.1
  have hR := pratt_label_valid_totient_ratio_card j d hdp hdC
  have hF : (d.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr hdp).ne'
  change (X:ℝ)*(|W d|/(d.totient:ℝ))≤(2:ℝ)^j*(X:ℝ)*U*(|W d|/((d:ℝ)*s))
  calc
    _ = ((X:ℝ)*(|W d|/((d:ℝ)*s)))*((d:ℝ)/(d.totient:ℝ))*s := by
      have hs' : s ≠ 0 := hs.1.ne'
      field_simp [hθ.ne',hs',hF] <;> ring
    _ ≤ ((X:ℝ)*(|W d|/((d:ℝ)*s)))*((2:ℝ)^j)*U := by
      have hs' : 0<s := hs.1
      exact mul_le_mul (mul_le_mul_of_nonneg_left hR (by positivity)) hs.2 hs.1.le (by positivity)
    _ = _ := by ring

theorem pratt_label_divisor_budget_abs_card (j : ℕ) (X : ℕ) (W : ℕ→ℝ) :
    prattLabelDivisorBudgetCard j X (fun d=>|W d|)=prattLabelDivisorBudgetCard j X W := by
  unfold prattLabelDivisorBudgetCard
  simp only [abs_abs]

#print axioms pratt_label_expectation_abs_budget_card
end
end Pratt
