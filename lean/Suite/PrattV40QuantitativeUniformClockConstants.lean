import Suite.PrattV40QuantitativeActualBlockCountTails

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

/-- The same absolute constants work at all stages, window lengths,
prime sets, row tests and initial states. The dependence is solely
on the absolute local failure gap. -/
theorem actual_uniform_many_admissible_exponential
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1) :
    ∃ theta c : ℝ, 0 < theta ∧ theta ≤ 1/2 ∧ 0 < c ∧
      ∀ (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (l : ℕ)
        (good : ∀ b : Pratt.PrattFKLState P, SmoothHistory P hP l b → Prop),
        (∀ b, (∑' t : SmoothHistory P hP l b,
          if good b t then smoothHistoryWeight hP l b t else 0) ≤ ENNReal.ofReal (1-δ)) →
        ∀ (n k : ℕ) (b : Pratt.PrattFKLState P), (1-theta)*(n:ℝ) ≤ k →
          actualBlockCountEventMass hP l good n k b ≤ ENNReal.ofReal (Real.exp (-c*n)) := by
  let D := Real.log 2 - Real.log (2-δ)
  have hD : 0 < D := sub_pos.mpr (Real.log_lt_log (by linarith) (by linarith))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD2 : D ≤ Real.log 2 := sub_le_self _ (Real.log_nonneg (by linarith))
  let theta := D / (2*Real.log 2)
  let c := D / 2
  refine ⟨theta,c,by dsimp [theta]; positivity,?_,by dsimp [c]; positivity,?_⟩
  · apply (div_le_iff₀ (mul_pos (by norm_num) hlog)).2
    convert hD2 using 1 <;> ring
  · intro P hP l good hGood n k b hk
    have h := actual_block_count_real_ratio hP l good 2 (1-δ) (by norm_num) (sub_nonneg.mpr hδ)
      hGood n k b
    have e : (1+(2-1)*(1-δ) : ℝ) = 2-δ := by ring
    rw [e] at h
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    have ee : (2-δ)^n / (2:ℝ)^k =
        Real.exp ((n:ℝ)*Real.log (2-δ) - (k:ℝ)*Real.log 2) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by linarith : 0 < 2-δ), Real.exp_log (by norm_num : 0 < (2:ℝ))]
    rw [ee]
    apply (Real.exp_le_exp).2
    have hl : theta * Real.log 2 = c := by
      dsimp [theta,c]
      field_simp <;> ring
    have H := mul_le_mul_of_nonneg_right hk hlog.le
    have hln := congrArg (fun x : ℝ => x*n) hl
    dsimp [c,D] at *
    nlinarith


#print axioms actual_uniform_many_admissible_exponential
end
end QuantitativePratt

