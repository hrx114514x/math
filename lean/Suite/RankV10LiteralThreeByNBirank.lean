import Suite.RankV10ReversedDifferentialFromOldChart
import Suite.RankV10BasisConjugatePair
import Suite.RankV10ThreeByNBirankGeometryBridge

namespace PPTRank
open scoped Matrix InnerProductSpace
set_option maxHeartbeats 2300000

/-- The actual three-by-n product-free surjective Gram realization of
rank n+1 has partial-transpose rank n+1. The earlier conservation and
global-differential premises are now proved, not inputs. The two
span assumptions simply say the displayed Gram ambient spaces are
their actual Gram spans. -/
theorem literal_three_by_n_product_free_birank
    {A B E E' I J : Type} [Fintype I] [Fintype J]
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
    (hspanC : Submodule.span ℂ (Set.range (fun ij : I × J => C (e ij.1) (f ij.2))) = ⊤)
    (hspanCp : Submodule.span ℂ (Set.range (fun ij : I × J => Cp (e ij.1) (f ij.2))) = ⊤)
    (M : Matrix (I × J) (I × J) ℂ)
    (hM : M = actualGramMatrix (fun ij : I × J => C (e ij.1) (f ij.2)))
    (hrank : Module.finrank ℂ (LinearMap.range M.mulVecLin) = Module.finrank ℂ B + 1)
    (productFree : ∀ (a : I → ℂ) (b : J → ℂ),
      (fun p : I × J => a p.1*b p.2) ≠ 0 →
        (fun p : I × J => a p.1*b p.2) ∉ LinearMap.range M.mulVecLin) :
    Module.finrank ℂ (LinearMap.range (partialFirst M).mulVecLin) = Module.finrank ℂ B + 1 := by
  classical
  have hE : Module.finrank ℂ E = Module.finrank ℂ B+1 := by
    rw [hM,matrix_gram_range_finrank_eq_column_span,hspanC,finrank_top] at hrank
    exact hrank
  have hn : 0 < Module.finrank ℂ B := Module.finrank_pos
  have ht (y : B) (hy : y ≠ 0) :=
    product_free_range_excludes_nonzero_rank_one_second_slices C _ g e f M hM productFree fullB y hy
  apply three_by_n_literal_birank_from_global_reversed_differential C Cp g hA fullA fullB e f hspanCp M hM hrank productFree
  obtain ⟨D,Dp,gD,_,_,rD,eD,_⟩ := reverse_crossed_gram_with_paired_slice_ranks C Cp g fullA fullB e f
  intro D' eD'
  have he : D' = D := e.ext fun i => LinearMap.ext fun y => (eD' i y).trans (eD i y).symm
  subst D'
  obtain ⟨cc,hadd,hsmul,hInv,hPair⟩ := reversed_basis_agreement_gives_antilinear_zero_pair C Cp g e D eD
  exact conjugate_paired_gram_global_differential_bound C (fun a b => Cp a b) D (fun a b => Dp a b)
    g gD hA hE ht (fun b hb => by rw [rD]; exact ht b hb) hn cc hadd hsmul hInv hPair

#print axioms literal_three_by_n_product_free_birank
end PPTRank
