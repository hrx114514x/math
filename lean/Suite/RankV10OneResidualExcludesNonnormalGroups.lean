import Suite.RankV10OneResidualNormalGroup
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder
set_option maxHeartbeats 3000000

/-- In a genuine codimension-one completion, an external group on
which the sole residual vanishes supplies a rank-one second slice.
The witness is a genuine eigenvector in its original coordinate space. -/
theorem zero_scalar_residual_on_group_produces_rank_one_slice
    {A B E V : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (U : Submodule ℂ A) (h : A)
    (cover : ∀ a : A, ∃ u : U, ∃ c : ℂ, a=(u:A)+c•h)
    (emb : V→ₗ[ℂ] B) (hinj : Function.Injective emb) (J : V→ₗᵢ[ℂ] E)
    (l : U→ₗ[ℂ] ℂ) (u₀ : U) (unit : l u₀=1)
    (S : V→ₗ[ℂ] V) (old : ∀ u : U,∀ y,C u (emb y)=l u • J y)
    (new : ∀ y,C h (emb y)=J (S y)) :
    ∃ b : B,b≠0 ∧ Module.finrank ℂ (LinearMap.range (C.flip b))=1 := by
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue S
  obtain ⟨y,hy⟩ := hz.exists_hasEigenvector
  obtain ⟨hy',yne⟩ := Module.End.hasEigenvector_iff.mp hy
  have eY := Module.End.mem_eigenspace_iff.mp hy'
  let b := emb y
  let v := J y
  have vne : v≠0 := fun e => yne (J.injective (e.trans (map_zero J).symm))
  refine ⟨b,(fun e=>yne (hinj (e.trans (map_zero emb).symm))),?_⟩
  have eq : LinearMap.range (C.flip b) = ℂ ∙ v := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      obtain ⟨u,c,rfl⟩ := cover a
      change C ((u:A)+c•h) (emb y) ∈ _
      rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,old,new,eY,map_smul,smul_smul,←add_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · apply Submodule.span_le.mpr
      intro x hx
      have ex : x=v := hx
      subst x
      refine ⟨u₀,?_⟩
      change C u₀ (emb y)=J y
      rw [old,unit,one_smul]
  rw [eq]
  exact finrank_span_singleton vne

end PPTRank

#print axioms PPTRank.zero_scalar_residual_on_group_produces_rank_one_slice
