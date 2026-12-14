import Suite.RankV10CleanChartUnitDetIdeal
import Suite.RankV10ActualKoszulIdealAnnihilation
namespace PPTRank
open scoped Matrix BigOperators

/-- Equality of the entire local section ideal with the independent
normal-coordinate ideal, including all redundant bottom rows. -/
theorem clean_koszul_local_block_equation_ideal_eq_normal
    {K T R : Type*} [Fintype K] [DecidableEq K] [CommRing R]
    (A : Matrix K K R) (B : Matrix T K R) (hA : IsUnit A.det) (x : K→R)
    (w : K⊕T→R) (hTop : ∀ i,w (Sum.inl i)=(A *ᵥ x) i)
    (hBottom : ∀ i,w (Sum.inr i)=(B *ᵥ x) i) :
    Ideal.span (Set.range w)=Ideal.span (Set.range x) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i =>
      rw [hTop]
      change ∑ j,A i j*x j ∈ Ideal.span (Set.range x)
      exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩)
    | inr i =>
      rw [hBottom]
      change ∑ j,B i j*x j ∈ Ideal.span (Set.range x)
      exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩)
  · rw [←clean_chart_unit_det_preserves_equations_ideal A hA x]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span ⟨Sum.inl i,hTop i⟩

/-- In the original local Koszul complex a function in the normal
coordinate ideal annihilates every cocycle by a true finite primitive. -/
theorem clean_koszul_local_block_normal_ideal_annihilates_homology
    {K T R : Type*} [Fintype K] [Fintype T] [LinearOrder (K⊕T)]
    [DecidableEq K] [CommRing R]
    (A : Matrix K K R) (B : Matrix T K R) (hA : IsUnit A.det) (x : K→R)
    (w : K⊕T→R) (hTop : ∀ i,w (Sum.inl i)=(A *ᵥ x) i)
    (hBottom : ∀ i,w (Sum.inr i)=(B *ᵥ x) i)
    (c : Finset (K⊕T)→R) (hc : ∀ s,weightedKoszulDifferential w c s=0)
    (f : R) (hf : f∈Ideal.span (Set.range x)) :
    ∃ p : Finset (K⊕T)→R, ∀ s,weightedKoszulDifferential w p s=f*c s := by
  apply actual_weighted_koszul_equation_ideal_annihilates_cocycles w c hc f
  rwa [clean_koszul_local_block_equation_ideal_eq_normal A B hA x w hTop hBottom]

#print axioms clean_koszul_local_block_equation_ideal_eq_normal
#print axioms clean_koszul_local_block_normal_ideal_annihilates_homology
end PPTRank
