import Suite.PrattV40QuantitativeActualBlockTilt
import Suite.PrattV40QuantitativeClockTilt

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

def actualBlockCountEventMass {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l : ℕ) (good : ∀ b : Pratt.PrattFKLState P, SmoothHistory P hP l b → Prop)
    (n k : ℕ) (b : Pratt.PrattFKLState P) : ℝ≥0∞ :=
  ∑' z : SmoothBlocks P hP l n b,
    if k ≤ smoothBlocksCount hP l good n b z then smoothBlocksWeight hP l n b z else 0

theorem actual_block_count_real_ratio {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l : ℕ) (good : ∀ b : Pratt.PrattFKLState P, SmoothHistory P hP l b → Prop)
    (u α : ℝ) (hu : 1 ≤ u) (hα : 0 ≤ α)
    (hGood : ∀ b, (∑' t : SmoothHistory P hP l b,
      if good b t then smoothHistoryWeight hP l b t else 0) ≤ ENNReal.ofReal α)
    (n k : ℕ) (b : Pratt.PrattFKLState P) :
    actualBlockCountEventMass hP l good n k b ≤ ENNReal.ofReal ((1+(u-1)*α)^n/u^k) := by
  have hu0 : 0 < u := by linarith
  rw [ENNReal.ofReal_div_of_pos (pow_pos hu0 k)]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hu0 k))))
    (Or.inl ENNReal.ofReal_ne_top)).2
  have h := actual_smooth_block_count_bound hP l good (ENNReal.ofReal (u-1))
    (ENNReal.ofReal α) hGood n k b
  have h1 : 1 + ENNReal.ofReal (u-1) = ENNReal.ofReal u := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) (sub_nonneg.mpr hu)]
    congr 1
    ring
  have h2 : 1 + ENNReal.ofReal (u-1) * ENNReal.ofReal α = ENNReal.ofReal (1+(u-1)*α) := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_mul (sub_nonneg.mpr hu),
      ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (sub_nonneg.mpr hu) hα)]
  rw [h1,h2,← ENNReal.ofReal_pow hu0.le,
    ← ENNReal.ofReal_pow (add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hu) hα))] at h
  rw [mul_comm]
  exact h

/-- Actual §6 event “at least a fraction of the trials are admissible,”
with all state-dependence inside the original stochastic kernel. -/
theorem actual_many_admissible_blocks_exp {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l : ℕ) (good : ∀ b : Pratt.PrattFKLState P, SmoothHistory P hP l b → Prop)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1)
    (hGood : ∀ b, (∑' t : SmoothHistory P hP l b,
      if good b t then smoothHistoryWeight hP l b t else 0) ≤ ENNReal.ofReal (1-δ)) :
    ∃ theta c : ℝ, 0 < theta ∧ theta ≤ 1/2 ∧ 0 < c ∧
      ∀ n k : ℕ, ∀ b, (1-theta)*(n:ℝ) ≤ k →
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
  · intro n k b hk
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

theorem actual_rare_smooth_block_count_tail {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (l : ℕ) (good : ∀ b : Pratt.PrattFKLState P, SmoothHistory P hP l b → Prop)
    (d theta : ℝ) (hd : 0 < d) (htheta : 0 < theta) (hsmall : Real.exp (-d) ≤ theta*d/2)
    (hGood : ∀ b, (∑' t : SmoothHistory P hP l b,
      if good b t then smoothHistoryWeight hP l b t else 0) ≤ ENNReal.ofReal (Real.exp (-2*d)))
    (n k : ℕ) (b : Pratt.PrattFKLState P) (hk : theta*(n:ℝ) ≤ k) :
    actualBlockCountEventMass hP l good n k b ≤ ENNReal.ofReal (Real.exp (-(theta*d/2)*n)) := by
  have hu : 1 ≤ Real.exp d := (Real.one_le_exp_iff).2 hd.le
  have hh := actual_block_count_real_ratio hP l good (Real.exp d) (Real.exp (-2*d))
    hu (Real.exp_nonneg _) hGood n k b
  have hbase : 1 + (Real.exp d - 1) * Real.exp (-2*d) ≤ Real.exp (Real.exp (-d)) := by
    have he : Real.exp d * Real.exp (-2*d) = Real.exp (-d) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [sub_mul, he, one_mul]
    linarith [Real.exp_nonneg (-2*d),Real.add_one_le_exp (Real.exp (-d))]
  have hbase0 : 0 ≤ 1 + (Real.exp d - 1) * Real.exp (-2*d) :=
    add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hu) (Real.exp_nonneg _))
  apply hh.trans
  apply ENNReal.ofReal_le_ofReal
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hbase0 hbase n)
    (pow_nonneg (Real.exp_nonneg d) k)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
  apply (Real.exp_le_exp).2
  have h1 := mul_le_mul_of_nonneg_left hsmall (show (0 : ℝ) ≤ n by positivity)
  have h2 := mul_le_mul_of_nonneg_right hk hd.le
  nlinarith

#print axioms actual_block_count_real_ratio
#print axioms actual_many_admissible_blocks_exp
#print axioms actual_rare_smooth_block_count_tail
end
end QuantitativePratt

