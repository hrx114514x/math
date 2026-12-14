import Suite.PrattV40QuantitativeGeometricStageWindows

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

def prattStageCap (A0 : ℝ) : ℕ → ℝ
  | 0 => A0
  | j+1 => ((nextPrattStageBase (prattStageCap A0 j)):ℝ)^5

theorem nextPrattStage_base_ge (A : ℝ) (hA : 1 ≤ A) :
    2*A ≤ (nextPrattStageBase A:ℝ) := by
  have h0 : Real.exp (Real.exp (10*A)) ≤ (nextPrattStageBase A:ℝ) := Nat.le_ceil _
  have h1 := Real.add_one_le_exp (10*A)
  have h2 := Real.add_one_le_exp (Real.exp (10*A))
  linarith

theorem prattStageCap_growth (A0 : ℝ) (hA0 : 1 ≤ A0) :
    ∀ j, (2:ℝ)^j*A0 ≤ prattStageCap A0 j := by
  intro j
  induction j with
  | zero => simp [prattStageCap]
  | succ j ih =>
    let A := prattStageCap A0 j
    have h1 : 1 ≤ A := by
      apply le_trans _ ih
      calc
        _ ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hA0
    have hN := nextPrattStage_base_ge A h1
    have hN1 : 1 ≤ (nextPrattStageBase A:ℝ) := by linarith
    have hNp : (nextPrattStageBase A:ℝ) ≤ (nextPrattStageBase A:ℝ)^5 := by
      conv_lhs => rw [← pow_one (nextPrattStageBase A:ℝ)]
      exact pow_le_pow_right₀ hN1 (by decide)
    calc
      _ = 2*((2:ℝ)^j*A0) := by rw [pow_succ]; ring
      _ ≤ 2*A := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ _ := hN.trans hNp

/-- Original stage cap domination: the geometric gain rate never
outgrows the previous truncation cap, uniformly in the stage. -/
theorem prattStage_mu_le_cap (A0 rho : ℝ) (hA0 : 1 ≤ A0)
    (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1) (j : ℕ) :
    (1+rho)^j/2 ≤ prattStageCap A0 j := by
  calc
    _ ≤ (2:ℝ)^j/2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _) (by norm_num)
    _ ≤ (2:ℝ)^j*A0 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := prattStageCap_growth A0 hA0 j

#print axioms prattStageCap_growth
#print axioms prattStage_mu_le_cap
end
end QuantitativePratt

