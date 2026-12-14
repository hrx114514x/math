import Suite.PrattV40QuantitativeActualEarlierPairTable
import Suite.PrattV40QuantitativeMultiClockBlockLength

namespace QuantitativePratt
open Filter Classical
noncomputable section

theorem source_target_union_primes (n k : ℕ) (p : ℕ) (hp : p ∈ sourceTargetPrimeUnion n k) :
    p.Prime ∧ n ≤ p ∧ p ≤ 2*(1000^(k-1)*n) := by
  obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hp
  have hi' := Finset.mem_range.mp hi
  obtain ⟨hP,hl,hU⟩ := mem_sourceTargetPrimeInterval.mp hp
  have hL : n ≤ (1000:ℕ)^i*n := by
    have P : 1 ≤ (1000:ℕ)^i := one_le_pow₀ (by decide)
    exact (one_mul n).symm.le.trans (Nat.mul_le_mul_right _ P)
  have hW : (1000:ℕ)^i*n ≤ 1000^(k-1)*n := Nat.mul_le_mul_right n
    (pow_le_pow_right₀ (by decide) (show i ≤ k-1 by omega))
  exact ⟨hP,hL.trans hl.le,hU.trans (Nat.mul_le_mul_left _ hW)⟩

theorem source_multi_group_and_time_cutoffs (n : ℕ) (μ : ℝ)
    (hn : 4 ≤ n) (hμ : 1/2 ≤ μ) (hμ' : μ ≤ Real.sqrt (Real.log n)) :
    let v := Real.log n
    let k := ⌈μ⌉₊
    let J := ⌊v/μ⌋₊
    k ≤ n ∧ (k:ℝ) ≤ 2*v ∧ (J:ℝ) ≤ 2*v := by
  intro v k J
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hv1 : 1 ≤ v := by
    have H := Real.log_le_log (by norm_num : 0 < (4:ℝ)) hnR
    have H4 : (1:ℝ) ≤ Real.log 4 := by
      rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9]
    exact H4.trans H
  have hvn : v ≤ (n:ℝ)-1 := Real.log_le_sub_one_of_pos hn0
  have hRoot : Real.sqrt v ≤ v := by
    have H := Real.sq_sqrt (by linarith : 0 ≤ v)
    nlinarith [Real.sqrt_nonneg v, mul_nonneg (show 0 ≤ v-1 by linarith) (show 0 ≤ v by linarith)]
  have hμv : μ ≤ v := hμ'.trans hRoot
  have hk : (k:ℝ) < μ+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨by exact_mod_cast (show (k:ℝ)≤n by linarith),by linarith,?_⟩
  have H : (J:ℝ) ≤ v/μ := Nat.floor_le (by positivity)
  apply H.trans
  apply (div_le_iff₀ (show 0 < μ by linarith)).2
  nlinarith [mul_le_mul_of_nonneg_right hμ (show 0 ≤ v by linarith)]

#print axioms source_target_union_primes
#print axioms source_multi_group_and_time_cutoffs
end
end QuantitativePratt
