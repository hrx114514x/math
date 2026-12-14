import Suite.RankV10EdgeProjectedGramRanks
import Suite.RankV10TilesMarginalFull
open scoped Matrix InnerProductSpace ComplexOrder
namespace PPTRank
open TilesEdge
set_option maxHeartbeats 1400000

private theorem span_basis_images_eq_range {I A E : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup E] [Module ℂ E]
    (b : Basis I ℂ A) (P : A→ₗ[ℂ]E) :
    Submodule.span ℂ (Set.range (fun i => P (b i))) = LinearMap.range P := by
  have e : P '' Set.range b = Set.range (fun i => P (b i)) := by
    ext x
    constructor
    · rintro ⟨y,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨b i,⟨i,rfl⟩,rfl⟩
  rw [←e,←Submodule.map_span,b.span_eq,Submodule.map_top]

/-- The true marginal of the pullback from a full local core has exactly
its core dimension, even when neither source retraction is orthogonal. -/
theorem retained_gram_first_marginal_exact_local_rank
    {I J A B U Q E : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup Q] [Module ℂ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (a : Basis I ℂ A) (b : Basis J ℂ B)
    (P : A→ₗ[ℂ]U) (Qp : B→ₗ[ℂ]Q)
    (pS : Function.Surjective P) (qS : Function.Surjective Qp)
    (D : U→ₗ[ℂ]Q→ₗ[ℂ]E)
    (full : ∀ u,(∀ z,D u z=0)→u=0) :
    Module.finrank ℂ (LinearMap.range (firstMarginal (actualGramMatrix
      (fun ij : I×J => D (P (a ij.1)) (Qp (b ij.2))))).mulVecLin) = Module.finrank ℂ U := by
  classical
  let T : U→ₗ[ℂ](J→E) := LinearMap.pi (fun j =>
    (LinearMap.applyₗ (Qp (b j))).comp D)
  let W : U→ₗ[ℂ]PiLp 2 (fun _ : J => E) :=
    (WithLp.linearEquiv 2 ℂ (J→E)).symm.toLinearMap.comp T
  have W0 (u : U) (h : W u=0) : u=0 := by
    apply full u
    intro z
    obtain ⟨x,rfl⟩ := qS z
    have Hz : ∀ j,D u (Qp (b j))=0 := by
      intro j
      have hh := congrArg (WithLp.linearEquiv 2 ℂ (J→E)) h
      change (WithLp.linearEquiv 2 ℂ (J→E)) ((WithLp.linearEquiv 2 ℂ (J→E)).symm (T u))=
        (WithLp.linearEquiv 2 ℂ (J→E)) 0 at hh
      rw [LinearEquiv.apply_symm_apply,map_zero] at hh
      exact congrFun hh j
    rw [←b.sum_repr x,map_sum,map_sum]
    simp only [map_smul,Hz,smul_zero,Finset.sum_const_zero]
  have WI : Function.Injective W := by
    intro u v h
    apply sub_eq_zero.mp
    exact W0 _ (by rw [map_sub,h,sub_self])
  let F := W.comp P
  have ge : firstMarginal (actualGramMatrix (fun ij : I×J =>
      D (P (a ij.1)) (Qp (b ij.2))))=actualGramMatrix (fun i => F (a i)) := by
    ext i j
    change (∑ k,⟪D (P (a i)) (Qp (b k)),D (P (a j)) (Qp (b k))⟫_ℂ)=⟪F (a i),F (a j)⟫_ℂ
    rw [PiLp.inner_apply]
    rfl
  have rr : LinearMap.range F = LinearMap.range W := by
    ext x
    constructor
    · rintro ⟨a,h⟩; exact ⟨P a,h⟩
    · rintro ⟨u,h⟩
      obtain ⟨a,rfl⟩ := pS u
      exact ⟨a,h⟩
  rw [ge,matrix_gram_range_finrank_eq_column_span,span_basis_images_eq_range,rr]
  exact LinearMap.finrank_range_of_inj WI

theorem retained_gram_second_marginal_exact_local_rank
    {I J A B U Q E : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (a : Basis I ℂ A) (b : Basis J ℂ B)
    (P : A→ₗ[ℂ]U) (Qp : B→ₗ[ℂ]Q)
    (pS : Function.Surjective P) (qS : Function.Surjective Qp)
    (D : U→ₗ[ℂ]Q→ₗ[ℂ]E)
    (full : ∀ z,(∀ u,D u z=0)→z=0) :
    Module.finrank ℂ (LinearMap.range (secondMarginal (actualGramMatrix
      (fun ij : I×J => D (P (a ij.1)) (Qp (b ij.2))))).mulVecLin) = Module.finrank ℂ Q :=
  retained_gram_first_marginal_exact_local_rank b a Qp P qS pS D.flip full

#print axioms retained_gram_first_marginal_exact_local_rank
#print axioms retained_gram_second_marginal_exact_local_rank
end PPTRank
