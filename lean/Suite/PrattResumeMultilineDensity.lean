import Suite.PrattResumeSieveGoodBands
import Suite.PrattV14SieveDensityUpper

namespace Pratt
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For k locally distinct affine roots, the actual finite signed density
    splits into the source's even truncations with weights k/p. -/
theorem pratt_multiform_density_factor (B : I→Finset ℕ) (K : I→ℕ) (k : ℕ)
    (hP : ∀ i p,p∈B i→p.Prime)
    (hB : ∀ i j,i≠j→Disjoint (B i) (B j)) :
    (∑ u : UpperSieveChoices B K, (upperSieveSign u:ℝ)*
      (((k^(upperSieveDenominator u).primeFactors.card:ℕ):ℝ)/(upperSieveDenominator u:ℝ)))
      = ∏ i, truncatedBandDensity (B i) (fun p=>(k:ℝ)/(p:ℝ)) (2*K i) := by
  classical
  have HI (i : I) :
      truncatedBandDensity (B i) (fun p=>(k:ℝ)/(p:ℝ)) (2*K i) =
       ∑ T : ↥(boundedSieveSubsets (B i) (2*K i)),
        (-1:ℝ)^T.val.card * ∏ p∈T.val,(k:ℝ)/(p:ℝ) := by
    rw [← bounded_subsets_density_eq_truncated]
    exact (Finset.sum_coe_sort _ (fun T : Finset ℕ =>
      (-1:ℝ)^T.card * ∏ p∈T,(k:ℝ)/(p:ℝ))).symm
  simp_rw [HI,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hsub (i : I) : (u i).val ⊆ B i := ((boundedSieveSubsets_mem _ _ _).mp (u i).prop).1
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset I)) (fun i=>(u i).val) := by
    intro i hi j hj hij
    exact (hB i j hij).mono (hsub i) (hsub j)
  have hF : (upperSieveDenominator u).primeFactors=upperSieveUnion u :=
    Nat.primeFactors_prod (upperSieveUnion_prime hP u)
  have hProduct : ((k^(upperSieveDenominator u).primeFactors.card:ℕ):ℝ)/
      (upperSieveDenominator u:ℝ) = ∏ p ∈ upperSieveUnion u,(k:ℝ)/(p:ℝ) := by
    rw [hF,Nat.cast_pow, Finset.prod_div_distrib,Finset.prod_const]
    unfold upperSieveDenominator
    rw [Nat.cast_prod]
  rw [hProduct]
  unfold upperSieveSign upperSieveUnion bandUnion
  rw [Int.cast_prod,Finset.prod_biUnion hdis,← Finset.prod_mul_distrib]
  simp

#print axioms pratt_multiform_density_factor
end
end Pratt
