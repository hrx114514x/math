import Suite.PrattV14SieveConductors
import Suite.PrattV14BandDensityTail

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Integral upper weights give the exact factorized density c₁, with
    each band truncated at its own even threshold. -/
theorem sieveConductorCoefficient_one_factorization
    (B : I→Finset ℕ) (K : I→ℕ)
    (hP : ∀ i p,p∈B i→p.Prime) (hB : ∀ i j,i≠j→Disjoint (B i) (B j)) :
    sieveConductorCoefficient (B:=B) (K:=K) 1 =
      ∏ i, ∑ T ∈ boundedSieveSubsets (B i) (2*K i),
        (-1:ℂ)^T.card * ∏ p∈T,(p:ℂ)⁻¹ := by
  classical
  have HI (i : I) :
      (∑ T∈boundedSieveSubsets (B i) (2*K i),
        (-1:ℂ)^T.card * ∏ p∈T,(p:ℂ)⁻¹) =
       ∑ T : ↥(boundedSieveSubsets (B i) (2*K i)),
        (-1:ℂ)^T.val.card * ∏ p∈T.val,(p:ℂ)⁻¹ :=
    (Finset.sum_coe_sort _ (fun T : Finset ℕ => (-1:ℂ)^T.card * ∏ p∈T,(p:ℂ)⁻¹)).symm
  simp_rw [HI,Fintype.prod_sum]
  simp only [sieveConductorCoefficient, one_dvd, if_true]
  apply Finset.sum_congr rfl
  intro u _
  have hsub (i : I) : (u i).val ⊆ B i := ((boundedSieveSubsets_mem _ _ _).mp (u i).prop).1
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset I)) (fun i=>(u i).val) := by
    intro i hi j hj hij
    exact (hB i j hij).mono (hsub i) (hsub j)
  unfold upperSieveSign upperSieveDenominator
  rw [Int.cast_prod,Nat.cast_prod,div_eq_mul_inv,← Finset.prod_inv_distrib]
  unfold upperSieveUnion bandUnion
  rw [Finset.prod_biUnion hdis,← Finset.prod_mul_distrib]
  simp

#print axioms sieveConductorCoefficient_one_factorization
end
end Pratt
