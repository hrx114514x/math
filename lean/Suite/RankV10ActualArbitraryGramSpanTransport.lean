import Suite.RankV10AbstractGramCone
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2400000

/-- Equal Gram data give a genuine linear isometry between the two
actual spans, carrying every original column, including dependent
columns. No extra common ambient rank assumption is needed. -/
theorem arbitrary_equal_gram_vectors_have_actual_isometric_transport
    {I E F : Type*} 
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x : I→E) (y : I→F)
    (same : ∀ i j,⟪x i,x j⟫_ℂ=⟪y i,y j⟫_ℂ) :
    let X := Finsupp.linearCombination ℂ x
    let Y := Finsupp.linearCombination ℂ y
    ∃ u : LinearMap.range X ≃ₗᵢ[ℂ] LinearMap.range Y,
      ∀ (v : I→₀ℂ), (u ⟨X v,⟨v,rfl⟩⟩ : F)=Y v := by
  classical
  let X := Finsupp.linearCombination ℂ x
  let Y := Finsupp.linearCombination ℂ y
  have hnorm (v : I→₀ℂ) : ‖X v‖ = ‖Y v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hi : ⟪X v,X v⟫_ℂ=⟪Y v,Y v⟫_ℂ := by
      simp only [X,Y,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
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
  have act (v : I→₀ℂ) : (e ⟨X v,⟨v,rfl⟩⟩:F)=Y v := by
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


theorem arbitrary_equal_gram_actual_span_transport
    {I E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x : I→E) (y : I→F)
    (same : ∀ i j,⟪x i,x j⟫_ℂ=⟪y i,y j⟫_ℂ) :
    ∃ u : Submodule.span ℂ (Set.range x) ≃ₗᵢ[ℂ] Submodule.span ℂ (Set.range y),
      ∀ i,(u ⟨x i,Submodule.subset_span (Set.mem_range_self i)⟩:F)=y i := by
  classical
  obtain ⟨u,act⟩ := arbitrary_equal_gram_vectors_have_actual_isometric_transport x y same
  let X := Finsupp.linearCombination ℂ x
  let Y := Finsupp.linearCombination ℂ y
  let S := Submodule.span ℂ (Set.range x)
  let T := Submodule.span ℂ (Set.range y)
  have hX : LinearMap.range X=S := Finsupp.range_linearCombination ℂ (v := x)
  have hY : LinearMap.range Y=T := Finsupp.range_linearCombination ℂ (v := y)
  refine ⟨(LinearIsometryEquiv.ofEq _ _ hX.symm).trans
    (u.trans (LinearIsometryEquiv.ofEq _ _ hY)),?_⟩
  intro i
  have h : X (Finsupp.single i 1)=x i := by simp [X,Finsupp.linearCombination_single]
  have hp : Y (Finsupp.single i 1)=y i := by simp [Y,Finsupp.linearCombination_single]
  have H := act (Finsupp.single i 1)
  have J : (⟨X (Finsupp.single i 1),⟨Finsupp.single i 1,rfl⟩⟩:LinearMap.range X)=
      LinearIsometryEquiv.ofEq _ _ hX.symm ⟨x i,Submodule.subset_span (Set.mem_range_self i)⟩ :=
    Subtype.ext h
  rwa [J,hp] at H

#print axioms arbitrary_equal_gram_actual_span_transport
end PPTRank

