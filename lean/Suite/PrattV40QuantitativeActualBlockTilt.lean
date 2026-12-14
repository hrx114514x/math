import Suite.PrattV40QuantitativeBlockHistory

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

/-- Exact Markov tilt for the actual normalized history kernel, without
an independence assumption for successive windows. -/
theorem actual_smooth_block_tilt {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l : ℕ) (good : ∀ b : Pratt.PrattFKLState P, SmoothHistory P hP l b → Prop)
    (v α : ℝ≥0∞)
    (hGood : ∀ b, (∑' t : SmoothHistory P hP l b,
      if good b t then smoothHistoryWeight hP l b t else 0) ≤ α) :
    ∀ n b, (∑' z : SmoothBlocks P hP l n b, smoothBlocksWeight hP l n b z *
      (1+v)^smoothBlocksCount hP l good n b z) ≤ (1+v*α)^n := by
  have hRow (b : Pratt.PrattFKLState P) :
      (∑' t : SmoothHistory P hP l b, smoothHistoryWeight hP l b t *
        (1+v)^(if good b t then (1:ℕ) else 0)) ≤ 1+v*α := by
    have hEq (t : SmoothHistory P hP l b) :
        smoothHistoryWeight hP l b t * (1+v)^(if good b t then (1:ℕ) else 0) =
        smoothHistoryWeight hP l b t + v*(if good b t then smoothHistoryWeight hP l b t else 0) := by
      by_cases h : good b t <;> simp [h,mul_add,add_mul,mul_comm]
    simp_rw [hEq]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, smoothHistoryLaw_total]
    exact add_le_add_left (mul_le_mul_left' (hGood b) v) 1
  intro n
  induction n with
  | zero =>
    intro b
    simp [SmoothBlocks,smoothBlocksCount,smoothBlocksWeight]
  | succ n ih =>
    intro b
    change (∑' z : Σ t : SmoothHistory P hP l b,
      SmoothBlocks P hP l n (smoothHistoryEndpoint hP l b t), _) ≤ _
    rw [ENNReal.tsum_sigma' (f := fun z : Σ t : SmoothHistory P hP l b,
      SmoothBlocks P hP l n (smoothHistoryEndpoint hP l b t) =>
       smoothBlocksWeight hP l (n+1) b z * (1+v)^smoothBlocksCount hP l good (n+1) b z)]
    have hTerm (t : SmoothHistory P hP l b)
        (z : SmoothBlocks P hP l n (smoothHistoryEndpoint hP l b t)) :
        smoothBlocksWeight hP l (n+1) b ⟨t,z⟩ *
          (1+v)^smoothBlocksCount hP l good (n+1) b ⟨t,z⟩ =
        (smoothHistoryWeight hP l b t * (1+v)^(if good b t then (1:ℕ) else 0)) *
        (smoothBlocksWeight hP l n _ z *
          (1+v)^smoothBlocksCount hP l good n _ z) := by
      simp only [smoothBlocksWeight,smoothBlocksCount,pow_add]
      ac_rfl
    simp_rw [hTerm,ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' t : SmoothHistory P hP l b,
          (smoothHistoryWeight hP l b t * (1+v)^(if good b t then (1:ℕ) else 0))*(1+v*α)^n :=
        ENNReal.tsum_le_tsum (fun t => mul_le_mul_left' (ih _) _)
      _ = (∑' t : SmoothHistory P hP l b,
          smoothHistoryWeight hP l b t * (1+v)^(if good b t then (1:ℕ) else 0))*(1+v*α)^n :=
        by rw [ENNReal.tsum_mul_right]
      _ ≤ _ := by
        rw [pow_succ']
        exact mul_le_mul_right' (hRow b) _

theorem actual_smooth_block_count_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l : ℕ) (good : ∀ b : Pratt.PrattFKLState P, SmoothHistory P hP l b → Prop)
    (v α : ℝ≥0∞)
    (hGood : ∀ b, (∑' t : SmoothHistory P hP l b,
      if good b t then smoothHistoryWeight hP l b t else 0) ≤ α) (n k : ℕ)
    (b : Pratt.PrattFKLState P) :
    (1+v)^k * (∑' z : SmoothBlocks P hP l n b,
      if k ≤ smoothBlocksCount hP l good n b z then smoothBlocksWeight hP l n b z else 0) ≤
      (1+v*α)^n := by
  rw [← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum (fun z => ?_)).trans
    (actual_smooth_block_tilt hP l good v α hGood n b)
  split_ifs with h
  · rw [mul_comm ((1+v)^k)]
    exact mul_le_mul_left' (pow_right_mono₀ (by simp : (1:ℝ≥0∞) ≤ 1+v) h) _
  · simp

#print axioms actual_smooth_block_tilt
#print axioms actual_smooth_block_count_bound
end
end QuantitativePratt
