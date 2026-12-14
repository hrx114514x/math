import Suite.RankV10ReverseCrossedRank
import Suite.RankV10GlobalDifferentialImpliesBirank
import Suite.RankV10NumericalProductFreeSlices
import Suite.RankV10SurplusOneComparison

open scoped Matrix InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 2400000

/-- The literal birank-(q+1,q+1) claim reduced to exactly the global
differential rank input of the reversed bilinear Gram image; clean local
normal injectivity is not substituted for that geometric input.
All other support/rank/product-free hypotheses are actual matrix data. -/
theorem three_by_n_literal_birank_from_global_reversed_differential
    {A B E E' I J : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (hA : Module.finrank ℂ A = 3)
    (fullA : ∀ a, (∀ b, C a b = 0) → a = 0)
    (fullB : ∀ b, (∀ a, C a b = 0) → b = 0)
    (e : Basis I ℂ A) (f : Basis J ℂ B)
    (hspan : Submodule.span ℂ (Set.range (fun ij : I × J => Cp (e ij.1) (f ij.2))) = ⊤)
    (M : Matrix (I × J) (I × J) ℂ)
    (hM : M = actualGramMatrix (fun ij : I × J => C (e ij.1) (f ij.2)))
    (hrank : Module.finrank ℂ (LinearMap.range M.mulVecLin) = Module.finrank ℂ B + 1)
    (productFree : ∀ (a : I → ℂ) (b : J → ℂ),
      (fun p : I × J => a p.1*b p.2) ≠ 0 →
        (fun p : I × J => a p.1*b p.2) ∉ LinearMap.range M.mulVecLin)
    (hGeom : ∀ D : A →ₗ[ℂ] B →ₗ[ℂ] E', (∀ i b, D (e i) b = Cp (e i) b) →
      ∀ x y, Module.finrank ℂ (LinearMap.range (productBilinearDifferential D x y)) ≤
        Module.finrank ℂ B + 1) :
    Module.finrank ℂ (LinearMap.range (partialFirst M).mulVecLin) = Module.finrank ℂ B + 1 := by
  obtain ⟨D,Dp,gD,aD,bD,rD,eD,pD⟩ := reverse_crossed_gram_with_paired_slice_ranks C Cp g fullA fullB e f
  have htwo (b : B) (hb : b ≠ 0) :
      2 ≤ Module.finrank ℂ (LinearMap.range (D.flip b)) := by
    rw [rD]
    exact product_free_range_excludes_nonzero_rank_one_second_slices C _ g e f M hM productFree fullB b hb
  have hsp : Submodule.span ℂ (Set.range (fun ij : I × J => D (e ij.1) (f ij.2))) = ⊤ := by
    simpa only [eD] using hspan
  have hfullD : gramSpan D ⊤ ⊤ = ⊤ := by
    apply le_antisymm le_top
    rw [← hsp]
    apply Submodule.span_le.mpr
    rintro _ ⟨ij,rfl⟩
    exact Submodule.subset_span ⟨e ij.1,Submodule.mem_top,f ij.2,Submodule.mem_top,rfl⟩
  have hup := three_by_n_upper_birank_from_global_differential_rank D _ gD hA aD hfullD htwo (hGeom D eD)
  have hlo : Module.finrank ℂ B < Module.finrank ℂ (LinearMap.range (partialFirst M).mulVecLin) := by
    rw [hM]
    apply literal_partial_transpose_surplus_one_lower C Cp g fullB e f hspan
    have hOld := hrank
    rw [hM] at hOld
    omega
  have he : Module.finrank ℂ (LinearMap.range (partialFirst M).mulVecLin) =
      Module.finrank ℂ E' := by
    rw [hM,pD,matrix_gram_range_finrank_eq_column_span,hsp,finrank_top]
  omega

#print axioms three_by_n_literal_birank_from_global_reversed_differential
end PPTRank
