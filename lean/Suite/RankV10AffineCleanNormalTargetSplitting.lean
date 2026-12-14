import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic
namespace PPTRank

/-- The injective clean normal Jacobian admits a literal target
splitting which makes its top block the identity. -/
theorem clean_normal_target_has_identity_block_splitting
    {N E : Type*} [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (A : N→ₗ[ℂ] E) (hA : Function.Injective A) :
    ∃ L : E→ₗ[ℂ] N,∃ W : Submodule ℂ E,∃ e : E≃ₗ[ℂ]N×W,
      W=LinearMap.ker L ∧ (∀ x,e (A x)=(x,0)) ∧
      Module.finrank ℂ N + Module.finrank ℂ W=Module.finrank ℂ E := by
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective A (LinearMap.ker_eq_bot.mpr hA)
  have hLA (x : N) : L (A x)=x := DFunLike.congr_fun hL x
  let W := LinearMap.ker L
  let D : E→ₗ[ℂ] E := LinearMap.id-A.comp L
  have hD (x : E) : D x=x-A (L x) := rfl
  have hDW (x : E) : D x∈W := by
    change L (D x)=0
    rw [hD,map_sub,hLA,sub_self]
  let F := L.prod (D.codRestrict W hDW)
  have hF : Function.Bijective F := by
    constructor
    · intro x y h
      have h₁ : L x=L y := congrArg Prod.fst h
      have h₂ : D x=D y := congrArg (fun z : N×W => (z.2:E)) h
      rw [hD,hD,h₁] at h₂
      have H := congrArg (fun z => z+A (L y)) h₂
      simpa using H
    · rintro ⟨n,z⟩
      refine ⟨A n+(z:E),?_⟩
      have hZ : L (z:E)=0 := z.2
      have hLz : L (A n+(z:E))=n := by rw [map_add,hLA,hZ,add_zero]
      apply Prod.ext
      · exact hLz
      · apply Subtype.ext
        change D (A n+(z:E))=(z:E)
        rw [hD,hLz]
        abel
  let e := LinearEquiv.ofBijective F hF
  refine ⟨L,W,e,rfl,?_,?_⟩
  · intro x
    apply Prod.ext
    · exact hLA x
    · apply Subtype.ext
      change D (A x)=0
      rw [hD,hLA,sub_self]
  · rw [←Module.finrank_prod]
    exact e.symm.finrank_eq

#print axioms clean_normal_target_has_identity_block_splitting
end PPTRank
