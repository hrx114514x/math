import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace PPTRank
open scoped InnerProductSpace

/-- The actual one-dimensional orthogonal remainder contributes one
linear scalar coordinate, not an arbitrary rank-one Gram completion. -/
theorem one_dimensional_orthogonal_residual_coordinate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (dim : Module.finrank ℂ S+1=Module.finrank ℂ E) :
    ∃ (w : E) (r : E→ₗ[ℂ] ℂ),
      w∈Sᗮ ∧ ⟪w,w⟫_ℂ=1 ∧
      (∀ y,r y=⟪w,y⟫_ℂ) ∧
      ∀ y,y=(S.orthogonalProjection y:E)+r y•w := by
  classical
  have dR : Module.finrank ℂ Sᗮ=1 := Submodule.finrank_add_finrank_orthogonal' dim
  let B := stdOrthonormalBasis ℂ Sᗮ
  let i : Fin (Module.finrank ℂ Sᗮ) := ⟨0,by omega⟩
  let v := B i
  let w : E := v
  have u : ⟪v,v⟫_ℂ=1 := by simpa using orthonormal_iff_ite.mp B.orthonormal i i
  have wunit : ⟪w,w⟫_ℂ=1 := u
  have vn : v≠0 := by
    intro h
    simpa [h] using u
  let r := (innerSL ℂ w).toLinearMap
  refine ⟨w,r,v.2,wunit,fun _=>rfl,?_⟩
  intro y
  let p := S.orthogonalProjection y
  let z := Sᗮ.orthogonalProjection y
  have hs : (p:E)+(z:E)=y := S.orthogonalProjection_add_orthogonalProjection_orthogonal y
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' v vn).mp dR z
  have eq : (z:E)=c•w := (congrArg Subtype.val hc).symm
  have o : ⟪w,(p:E)⟫_ℂ=0 := by
    have zo : ⟪(p:E),w⟫_ℂ=0 := (Submodule.mem_orthogonal S w).mp v.2 p p.2
    rw [←inner_conj_symm,zo,map_zero]
  have rc : r y=c := by
    change ⟪w,y⟫_ℂ=c
    rw [←hs,eq,inner_add_right,o,zero_add,inner_smul_right,wunit,mul_one]
  rw [rc,←eq]
  exact hs.symm

end PPTRank

#print axioms PPTRank.one_dimensional_orthogonal_residual_coordinate
