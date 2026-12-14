import Suite.PrattV14UpperSieveExpansion
import Suite.PrattV14CRTNegInverse

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem upperSieveDenominator_squarefree {B : I→Finset ℕ} {K : I→ℕ}
    (hP : ∀ i p,p∈B i→p.Prime) (u : UpperSieveChoices B K) :
    Squarefree (upperSieveDenominator u) :=
  distinct_prime_product_squarefree _ (upperSieveUnion_prime hP u)

theorem upperSieveSign_abs {B : I→Finset ℕ} {K : I→ℕ} (u : UpperSieveChoices B K) :
    |upperSieveSign u|=1 := by
  simp [upperSieveSign, Finset.abs_prod, abs_pow]

/-- Actual prime-count upper sieve, with a unit sign per unique denominator
    and the literal negative-inverse CRT progression for every inner count.
    All interval endpoints here are exact integer endpoints. -/
theorem upperSieve_negInverse_majorant (B : I→Finset ℕ) (K : I→ℕ) (M : Finset ℕ) (q : ℕ)
    (hP : ∀ i p,p∈B i→p.Prime)
    (hAvoid : ∀ m∈M, (m*q+1).Prime → ∀ i p,p∈B i→p<m*q+1)
    (hq : ∀ u : UpperSieveChoices B K, q.Coprime (upperSieveDenominator u)) :
    (∑ m∈M, if (m*q+1).Prime then (1:ℤ) else 0) ≤
      ∑ u : UpperSieveChoices B K,
        upperSieveSign u * (∑ m∈M,
          if (m:ZMod (upperSieveDenominator u)) =
             squarefreeNegInvPerm (upperSieveDenominator u)
               (upperSieveDenominator_squarefree hP u)
               (q:ZMod (upperSieveDenominator u)) then (1:ℤ) else 0) := by
  classical
  calc
    _ ≤ ∑ m∈M, ∏ i, evenBandIE (B i) (fun p=>p∣m*q+1) (K i) := by
      apply Finset.sum_le_sum
      intro m hm
      by_cases hp : (m*q+1).Prime
      · rw [if_pos hp]
        have h0 (i : I) : (B i).filter (fun p=>p∣m*q+1)=∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro p hmem
          obtain ⟨h,hd⟩ := Finset.mem_filter.mp hmem
          rcases (Nat.dvd_prime hp).mp hd with he | he
          · exact (hP i p h).ne_one he
          · exact (Nat.ne_of_lt (hAvoid m hm hp i p h)) he
        simp only [fun i=>evenBandIE_zero_forbidden (B i) (fun p=>p∣m*q+1) (K i) (h0 i),
          Finset.prod_const_one, le_refl]
      · rw [if_neg hp]
        exact Finset.prod_nonneg (fun i _=>evenBandIE_nonneg (B i) (fun p=>p∣m*q+1) (K i))
    _ = _ := by
      simp_rw [upperSieve_product_expansion B K hP]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      have HH := squarefreeNegInv_characterization (upperSieveDenominator u)
        (upperSieveDenominator_squarefree hP u) m q (hq u)
      by_cases Hd : upperSieveDenominator u∣m*q+1
      · simp [Hd,HH.mp Hd]
      · have Hneq : (m:ZMod (upperSieveDenominator u)) ≠ _ := fun Hj=>Hd (HH.mpr Hj)
        simp [Hd,Hneq]

#print axioms upperSieveSign_abs
#print axioms upperSieve_negInverse_majorant
end
end Pratt
