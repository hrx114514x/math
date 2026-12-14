import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Complex.Basic
namespace PPTRank

/-- Actual punctured first/second coordinate chart as the kernel of its
pivot coordinate functional, with no auxiliary embedding assumption. -/
noncomputable def segrePuncturedCoordinateSpaceEquiv
    {I U : Type*} [Fintype I] [DecidableEq I] [AddCommGroup U] [Module ℂ U]
    (b : Basis I ℂ U) (i : I) :
    ({j : I // j≠i}→ℂ)≃ₗ[ℂ] LinearMap.ker (b.coord i) := by
  classical
  let embed (v : {j : I // j≠i}→ℂ) (j : I) : ℂ := if h : j≠i then v ⟨j,h⟩ else 0
  let F : ({j : I // j≠i}→ℂ)→ₗ[ℂ] U :=
    { toFun := fun v => b.equivFun.symm (embed v)
      map_add' := by
        intro f g
        rw [←map_add]
        congr 1
        funext j
        by_cases H : j=i
        · subst j; simp [embed]
        · simp [embed,H]
      map_smul' := by
        intro r f
        rw [←map_smul]
        congr 1
        funext j
        by_cases H : j=i
        · subst j; simp [embed]
        · simp [embed,H] }
  have hF (v : {j : I // j≠i}→ℂ) : F v∈LinearMap.ker (b.coord i) := by
    change b.repr (b.equivFun.symm (embed v)) i=0
    have H := congrFun (b.equivFun.apply_symm_apply (embed v)) i
    change b.repr (b.equivFun.symm (embed v)) i=embed v i at H
    rw [H]
    simp [embed]
  let G := F.codRestrict _ hF
  have hG : Function.Bijective G := by
    constructor
    · intro x y h
      have H : b.equivFun.symm (embed x)=b.equivFun.symm (embed y) := congrArg Subtype.val h
      have H' := b.equivFun.symm.injective H
      funext j
      have E := congrFun H' (j:I)
      simpa only [embed,dif_pos j.2] using E
    · intro v
      let x : {j : I // j≠i}→ℂ := fun j => b.equivFun (v:U) j
      refine ⟨x,?_⟩
      apply Subtype.ext
      change b.equivFun.symm (embed x)=(v:U)
      apply b.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext j
      by_cases H : j=i
      · subst j
        have hv : b.equivFun (v:U) i=0 := v.2
        simp [embed,hv]
      · simp [embed,H,x]
  exact LinearEquiv.ofBijective G hG

#print axioms segrePuncturedCoordinateSpaceEquiv
end PPTRank
