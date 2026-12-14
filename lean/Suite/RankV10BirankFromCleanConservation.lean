import Suite.RankV10ActualExtraRegularZero
import Suite.RankV10ThreeByNBirankGeometryBridge

open scoped InnerProductSpace Matrix
namespace PPTRank
set_option maxHeartbeats 2100000

/-- The exact geometric conservation statement still to formalize:
an n+1-coordinate quotient preserving every old normal image cannot
have an additional regular zero. This is the one remaining ingredient
needed for the actual three-by-n birank, not a differential rank assumption. -/
def CleanZeroConservation {A B E : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) : Prop :=
  ∀ (Q : E →ₗ[ℂ] (Fin (Module.finrank ℂ B + 1) → ℂ)) (p : A × B),
    (∀ x y, x ≠ 0 → y ≠ 0 → C x y = 0 →
      Disjoint (LinearMap.ker Q) (LinearMap.range (productBilinearDifferential C x y))) →
    Q (C p.1 p.2) = 0 →
    Function.Surjective (Q.comp (productBilinearDifferential C p.1 p.2)) →
    C p.1 p.2 = 0

/-- The global affine differential bound follows from exactly the
clean-zero conservation statement, using the explicitly constructed
compatible extra zero. -/
theorem global_differential_rank_of_clean_zero_conservation
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A = 3)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (hConservation : CleanZeroConservation C) (x : A) (y : B) :
    Module.finrank ℂ (LinearMap.range (productBilinearDifferential C x y)) ≤
      Module.finrank ℂ B + 1 := by
  by_contra hn
  obtain ⟨Q,u,hu,hQu,hSurj,hKeep⟩ := high_derivative_forces_actual_extra_regular_zero
    C Cp g hA htwo (x,y) (by dsimp only; omega)
  exact hu (hConservation Q u hKeep hQu hSurj)

/-- Literal product-free three-by-n birank under exactly clean-zone
intersection conservation for the actual reversed family. The full
input is matrix rank/support/conservation, and all differential,
projection and linear-algebraic parts of the implication are checked. -/
theorem literal_three_by_n_birank_of_clean_zero_conservation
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
    (hspan : Submodule.span ℂ (Set.range (fun ij : I × J => Cp (e ij.1) (f ij.2))) = ⊤)
    (M : Matrix (I × J) (I × J) ℂ)
    (hM : M = actualGramMatrix (fun ij : I × J => C (e ij.1) (f ij.2)))
    (hrank : Module.finrank ℂ (LinearMap.range M.mulVecLin) = Module.finrank ℂ B + 1)
    (productFree : ∀ (a : I → ℂ) (b : J → ℂ),
      (fun p : I × J => a p.1*b p.2) ≠ 0 →
        (fun p : I × J => a p.1*b p.2) ∉ LinearMap.range M.mulVecLin)
    (hConservation : ∀ D : A →ₗ[ℂ] B →ₗ[ℂ] E',
      (∀ i b, D (e i) b = Cp (e i) b) → CleanZeroConservation D) :
    Module.finrank ℂ (LinearMap.range (partialFirst M).mulVecLin) = Module.finrank ℂ B + 1 := by
  apply three_by_n_literal_birank_from_global_reversed_differential C Cp g hA fullA fullB e f hspan M hM hrank productFree
  obtain ⟨D,Dp,gD,aD,bD,rD,eD,pD⟩ := reverse_crossed_gram_with_paired_slice_ranks C Cp g fullA fullB e f
  intro D' eD'
  have he : D' = D := e.ext fun i => LinearMap.ext fun b => (eD' i b).trans (eD i b).symm
  subst D'
  apply global_differential_rank_of_clean_zero_conservation D _ gD hA _ (hConservation D eD)
  intro b hb
  rw [rD b]
  exact product_free_range_excludes_nonzero_rank_one_second_slices C _ g e f M hM productFree fullB b hb

#print axioms global_differential_rank_of_clean_zero_conservation
#print axioms literal_three_by_n_birank_of_clean_zero_conservation
end PPTRank
