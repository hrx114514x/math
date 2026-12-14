import Suite.FKSRationalExactSampling
import Suite.FKSSamplingThinningDenominator
import Suite.FKSSamplingNearCliqueMoment

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
noncomputable section

def samplingRankIntegerDen (k : ℕ) : ℕ := k^2-k+1

def samplingAllRankDen (n : ℕ) : ℕ :=
  ∏ k∈Finset.range (n+1),samplingRankIntegerDen k

theorem sampling_rat_discount_formula (k : ℕ) (hk : 1≤k) :
    rationalDiscount k=(k:ℚ)/(samplingRankIntegerDen k:ℚ) := by
  have h : k≤k^2 := by nlinarith [sq_nonneg ((k:ℤ)-1)]
  have HF : (samplingRankIntegerDen k:ℝ)=(k:ℝ)^2-k+1 := by
    unfold samplingRankIntegerDen
    push_cast [Nat.cast_sub h]
    rfl
  have H : (rationalDiscount k:ℝ)=(k:ℝ)/(samplingRankIntegerDen k:ℝ) := by
    rw [rationalDiscount_cast,sampling_discount_formula hk,HF]
  apply (Rat.cast_injective (α:=ℝ))
  push_cast
  exact H

theorem sampling_discount_target_grid (k n D : ℕ) (q : ℚ) (hk : 1≤k) (hn : k≤n)
    (hQ : denominatorGrid D q) :
    denominatorGrid (D*samplingAllRankDen n) (rationalDiscount k*q) := by
  obtain ⟨z,hz⟩ := hQ
  have hPos : 0<samplingRankIntegerDen k := by unfold samplingRankIntegerDen; omega
  have hQpos : (0:ℚ)<samplingRankIntegerDen k := by exact_mod_cast hPos
  have hGrid : denominatorGrid (D*samplingRankIntegerDen k) (rationalDiscount k*q) := by
    refine ⟨(k:ℤ)*z,?_⟩
    rw [sampling_rat_discount_formula k hk,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
    have H : ((k:ℚ)/(samplingRankIntegerDen k:ℚ)*q)*((D:ℚ)*(samplingRankIntegerDen k:ℚ))=
        (k:ℚ)*(q*(D:ℚ)) := by
      field_simp [hQpos.ne'] <;> ring
    rw [H,hz]
  have hDiv : samplingRankIntegerDen k∣samplingAllRankDen n :=
    Finset.dvd_prod_of_mem samplingRankIntegerDen (Finset.mem_range.mpr (by omega))
  exact denominatorGrid_multiple (Nat.mul_dvd_mul_left _ hDiv) hGrid

theorem sampling_all_rank_den_bound (n : ℕ) :
    0<samplingAllRankDen n ∧ samplingAllRankDen n≤((n+1)^2)^(n+1) := by
  constructor
  · exact Finset.prod_pos fun e _=>by unfold samplingRankIntegerDen; omega
  · unfold samplingAllRankDen
    calc
      _ ≤ ∏ _k∈Finset.range (n+1),(n+1)^2 := by
        apply Finset.prod_le_prod'
        intro k hk
        have hk' : k≤n := by have := Finset.mem_range.mp hk; omega
        have H := Nat.pow_le_pow_left hk' 2
        have HE : (n+1)^2=n^2+2*n+1 := by ring
        unfold samplingRankIntegerDen
        omega
      _ = _ := by simp

#print axioms sampling_discount_target_grid
#print axioms sampling_all_rank_den_bound
end
end FKS
