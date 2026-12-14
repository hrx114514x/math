import Suite.PrattResumeMultiplierIndex

namespace Pratt
open scoped BigOperators
noncomputable section

def prattScale (i : ℕ) : ℝ := (2:ℝ)^i*Real.log 2

theorem prattScale_pos (i : ℕ) : 0<prattScale i := by
  unfold prattScale
  exact mul_pos (by positivity) (Real.log_pos (by norm_num))

theorem prattScale_half_le (i : ℕ) : (1/2:ℝ)≤prattScale i := by
  have hlog2 : (1/2:ℝ)≤Real.log 2 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at H
    linarith
  have H := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ)≤2) : 1≤(2:ℝ)^i)
    (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  exact hlog2.trans (by unfold prattScale; simpa using H)

theorem prattMultiplierIndex_log_range (i m : ℕ) (hm : m∈prattMultiplierIndex i) :
    0<m ∧ prattScale i≤Real.log (m:ℝ) ∧ Real.log (m:ℝ)<2*prattScale i := by
  have hM := Finset.mem_Ico.mp hm
  change (2:ℕ)^((2:ℕ)^i)≤m ∧ m<(2:ℕ)^((2:ℕ)^(i+1)) at hM
  have hmp : 0<m := (by positivity : 0<(2:ℕ)^((2:ℕ)^i)).trans_le hM.1
  have H₁ := Real.log_le_log (by positivity : 0<(((2:ℕ)^((2:ℕ)^i):ℕ):ℝ))
    (by exact_mod_cast hM.1 : (((2:ℕ)^((2:ℕ)^i):ℕ):ℝ)≤(m:ℝ))
  have H₂ := Real.log_lt_log (by exact_mod_cast hmp : 0<(m:ℝ))
    (by exact_mod_cast hM.2 : (m:ℝ)<(((2:ℕ)^((2:ℕ)^(i+1)):ℕ):ℝ))
  simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at H₁ H₂
  unfold prattScale
  rw [pow_succ] at H₂
  exact ⟨hmp,H₁,H₂.trans_eq (by ring)⟩

/-- In the nontrivial index bands, every possible dyad has log M at
    least half the nominal initial scale. -/
theorem prattIndexDyads_log_lower (i d : ℕ) (hi : 1 ≤ i) (hd : d∈prattIndexDyads i) :
    prattScale i/2≤Real.log (((2:ℕ)^d:ℕ):ℝ) := by
  have hd' : (2:ℕ)^i-1≤d := (Finset.mem_Ico.mp hd).1
  have hpow : (2:ℕ)≤2^i := by
    simpa only [pow_one] using pow_le_pow_right' (by decide : 1≤(2:ℕ)) hi
  have hall : (2:ℕ)^i≤2*d := by omega
  have H : (2:ℝ)^i≤2*(d:ℝ) := by exact_mod_cast hall
  unfold prattScale
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have H' := mul_le_mul_of_nonneg_right H (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  nlinarith only [H']

theorem prattScale_large (i : ℕ) (hi : 12 ≤ i) :
    3904*Real.log 2≤prattScale i := by
  have H := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hi
  have H' : (3904:ℝ)≤(2:ℝ)^i := (by norm_num : (3904:ℝ)≤2^12).trans H
  exact mul_le_mul_of_nonneg_right H' (Real.log_nonneg (by norm_num : (1:ℝ)≤2))

#print axioms prattMultiplierIndex_log_range
#print axioms prattIndexDyads_log_lower
end
end Pratt
