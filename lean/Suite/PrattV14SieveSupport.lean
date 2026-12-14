import Suite.PrattV14SieveMajorant
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Deterministic band-budget support. Taking U_i=(log z) 2^(-i)
    gives exactly the source support exponent from the geometric bands. -/
theorem upperSieveDenominator_log_support {B : I→Finset ℕ} {K : I→ℕ}
    (hP : ∀ i p,p∈B i→p.Prime) (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (U : I→ℝ) (hU : ∀ i,0≤U i)
    (hlogs : ∀ i p,p∈B i→Real.log p≤U i)
    (u : UpperSieveChoices B K) :
    Real.log (upperSieveDenominator u:ℕ) ≤ ∑ i, (2*(K i:ℝ))*U i := by
  classical
  have hsub (i : I) : (u i).val ⊆ B i := ((boundedSieveSubsets_mem _ _ _).mp (u i).prop).1
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset I)) (fun i=>(u i).val) := by
    intro i hi j hj hij
    exact (hB i j hij).mono (hsub i) (hsub j)
  unfold upperSieveDenominator upperSieveUnion bandUnion
  rw [Nat.cast_prod,Real.log_prod _ _ (fun p hp=>by
    exact_mod_cast (upperSieveUnion_prime hP u p hp).ne_zero)]
  rw [Finset.sum_biUnion hdis]
  apply Finset.sum_le_sum
  intro i _
  have hcard : ((u i).val.card:ℝ) ≤ 2*(K i:ℝ) := by
    exact_mod_cast ((boundedSieveSubsets_mem _ _ _).mp (u i).prop).2
  calc
    _ ≤ ∑ _p∈(u i).val,U i :=
      Finset.sum_le_sum (fun p hp=>hlogs i p (hsub i hp))
    _ = ((u i).val.card:ℝ)*U i := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (hU i)

/-- Divisors inherit the same band support. -/
theorem upperSieveDivisor_log_support {B : I→Finset ℕ} {K : I→ℕ}
    (hP : ∀ i p,p∈B i→p.Prime) (hB : ∀ i j,i≠j→Disjoint (B i) (B j))
    (U : I→ℝ) (hU : ∀ i,0≤U i)
    (hlogs : ∀ i p,p∈B i→Real.log p≤U i)
    (u : UpperSieveChoices B K) (r : ℕ) (hr : r∣upperSieveDenominator u) :
    Real.log r ≤ ∑ i,(2*(K i:ℝ))*U i := by
  have hp := Nat.pos_of_ne_zero (upperSieveDenominator_squarefree hP u).ne_zero
  have hr0 := Nat.pos_of_dvd_of_pos hr hp
  exact (Real.log_le_log (by exact_mod_cast hr0)
    (by exact_mod_cast Nat.le_of_dvd hp hr)).trans (upperSieveDenominator_log_support hP hB U hU hlogs u)

#print axioms upperSieveDenominator_log_support
#print axioms upperSieveDivisor_log_support
end
end Pratt
