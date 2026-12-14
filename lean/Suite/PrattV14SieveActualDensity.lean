import Suite.PrattV14SieveDensityUpper

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

/-- Exact analytic-model identification of the actual sieve constant
    coefficient, with the actual weight 1/p and each actual even cutoff. -/
theorem sieveConductorCoefficient_one_density {I : Type*} [Fintype I] [DecidableEq I]
    (B : I→Finset ℕ) (K : I→ℕ)
    (hP : ∀ i p,p∈B i→p.Prime) (hB : ∀ i j,i≠j→Disjoint (B i) (B j)) :
    sieveConductorCoefficient (B:=B) (K:=K) 1 =
      ((∏ i,truncatedBandDensity (B i) (fun p=>(p:ℝ)⁻¹) (2*K i)):ℝ) := by
  rw [sieveConductorCoefficient_one_factorization B K hP hB]
  push_cast [← bounded_subsets_density_eq_truncated]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro T _
  simp

theorem sieveConductorCoefficient_one_density_upper {I : Type*} [Fintype I] [DecidableEq I]
    (B : I→Finset ℕ) (K : I→ℕ)
    (hP : ∀ i p,p∈B i→p.Prime) (hB : ∀ i j,i≠j→Disjoint (B i) (B j)) :
    ‖sieveConductorCoefficient (B:=B) (K:=K) 1‖ ≤
      (∏ i, ∏ p∈B i,(1-(p:ℝ)⁻¹)) *
        Real.exp (∑ i,Real.exp (4*(∑ p∈B i,(p:ℝ)⁻¹))/(2:ℝ)^(2*K i)) := by
  rw [sieveConductorCoefficient_one_density B K hP hB,Complex.norm_real,Real.norm_eq_abs]
  have HE (i : I) :
      2*(∑ p∈B i,(p:ℝ)⁻¹)+(∑ p∈B i,(p:ℝ)⁻¹)/(1-(1/2:ℝ)) =
        4*(∑ p∈B i,(p:ℝ)⁻¹) := by ring
  refine (truncatedBandDensity_family_norm_upper (Finset.univ : Finset I) B
    (fun p=>(p:ℝ)⁻¹) (fun i=>2*K i) (1/2) (by norm_num) ?_).trans_eq ?_
  · intro i _ p hp
    refine ⟨by positivity,?_⟩
    change (p:ℝ)⁻¹≤1/2
    rw [← one_div]
    exact div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) (by exact_mod_cast (hP i p hp).two_le)
  · simp_rw [HE]

#print axioms sieveConductorCoefficient_one_density
#print axioms sieveConductorCoefficient_one_density_upper
end
end Pratt
