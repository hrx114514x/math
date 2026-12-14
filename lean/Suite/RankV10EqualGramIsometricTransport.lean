import Suite.RankV10AbstractGramCone
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2400000

/-- Equal Gram data give a genuine linear isometry between the two
actual spans, carrying every original column, including dependent
columns. No extra common ambient rank assumption is needed. -/
theorem equal_gram_vectors_have_actual_isometric_transport
    {I E F : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x : I→E) (y : I→F)
    (same : ∀ i j,⟪x i,x j⟫_ℂ=⟪y i,y j⟫_ℂ) :
    let X := Fintype.linearCombination ℂ x
    let Y := Fintype.linearCombination ℂ y
    ∃ u : LinearMap.range X ≃ₗᵢ[ℂ] LinearMap.range Y,
      ∀ (v : I→ℂ), (u ⟨X v,⟨v,rfl⟩⟩ : F)=Y v := by
  classical
  let X := Fintype.linearCombination ℂ x
  let Y := Fintype.linearCombination ℂ y
  have hnorm (v : I→ℂ) : ‖X v‖ = ‖Y v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hi : ⟪X v,X v⟫_ℂ=⟪Y v,Y v⟫_ℂ := by
      simp only [X,Y,Fintype.linearCombination_apply,sum_inner,inner_sum,
        inner_smul_left,inner_smul_right,same]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).trans <|
      (congrArg Complex.re hi).trans (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  have hk : LinearMap.ker X=LinearMap.ker Y := by
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro hv
      apply norm_eq_zero.mp
      rw [←hnorm v,hv,norm_zero]
    · intro hv
      apply norm_eq_zero.mp
      rw [hnorm v,hv,norm_zero]
  let e : LinearMap.range X ≃ₗ[ℂ] LinearMap.range Y :=
    X.quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq _ _ hk).trans Y.quotKerEquivRange)
  have act (v : I→ℂ) : (e ⟨X v,⟨v,rfl⟩⟩:F)=Y v := by
    change (Y.quotKerEquivRange
      (Submodule.quotEquivOfEq _ _ hk (X.quotKerEquivRange.symm ⟨X v,_⟩)) : F)=_
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    change (Y.quotKerEquivRange (Submodule.quotEquivOfEq _ _ hk (Submodule.Quotient.mk v)) : F)=_
    rw [Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivRange_apply_mk]
  let u : LinearMap.range X ≃ₗᵢ[ℂ] LinearMap.range Y :=
    { e with
      norm_map' := by
        rintro ⟨_,⟨v,rfl⟩⟩
        change ‖(e ⟨X v,⟨v,rfl⟩⟩:F)‖=‖X v‖
        rw [act,hnorm] }
  exact ⟨u,act⟩

end PPTRank

#print axioms PPTRank.equal_gram_vectors_have_actual_isometric_transport
