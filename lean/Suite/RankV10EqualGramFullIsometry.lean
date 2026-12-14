import Suite.RankV10EqualGramIsometricTransport
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2300000

/-- When the output Gram span has the full available input dimension,
the actual isometry acts on every vector, not only on a dependent
list of input columns. -/
theorem equal_gram_full_input_has_actual_linear_isometry
    {I E F : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x : I→E) (y : I→F)
    (same : ∀ i j,⟪x i,x j⟫_ℂ=⟪y i,y j⟫_ℂ)
    (rank : Module.finrank ℂ E ≤
      Module.finrank ℂ (Submodule.span ℂ (Set.range y))) :
    ∃ T : E→ₗᵢ[ℂ] F,
      (∀ z,T z∈Submodule.span ℂ (Set.range y)) ∧ ∀ i,T (x i)=y i := by
  classical
  let X := Fintype.linearCombination ℂ x
  let Y := Fintype.linearCombination ℂ y
  obtain ⟨u,act⟩ := equal_gram_vectors_have_actual_isometric_transport x y same
  have rY : LinearMap.range Y=Submodule.span ℂ (Set.range y) := Fintype.range_linearCombination _ _
  have d : Module.finrank ℂ (LinearMap.range X)=Module.finrank ℂ (LinearMap.range Y) :=
    u.toLinearEquiv.finrank_eq
  have topX : LinearMap.range X=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have bor := Submodule.finrank_mono (show LinearMap.range X≤(⊤:Submodule ℂ E) from le_top)
    rw [finrank_top] at bor
    exact le_antisymm bor (by rw [d,rY]; exact rank)
  let ins : E→ₗᵢ[ℂ] LinearMap.range X :=
    { (LinearMap.id : E→ₗ[ℂ] E).codRestrict _ (fun z => by change z∈LinearMap.range X; rw [topX]; trivial) with
      norm_map' := fun z=>rfl }
  let T := (LinearMap.range Y).subtypeₗᵢ.comp (u.toLinearIsometry.comp ins)
  refine ⟨T,fun z => rY ▸ (u (ins z)).2,?_⟩
  intro i
  let v : I→ℂ := Pi.single i 1
  have sX : X v=x i := by simp [X,v,Fintype.linearCombination_apply,Pi.single_apply]
  have sY : Y v=y i := by simp [Y,v,Fintype.linearCombination_apply,Pi.single_apply]
  rw [←sX,←sY]
  exact act v

end PPTRank

#print axioms PPTRank.equal_gram_full_input_has_actual_linear_isometry
