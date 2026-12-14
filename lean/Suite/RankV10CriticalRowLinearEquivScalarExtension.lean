import Mathlib.LinearAlgebra.Matrix.ToLin
namespace PPTRank
open scoped Matrix

/-- Literal extension of a finite coordinate row equivalence from the
base field into the affine polynomial localization. -/
noncomputable def criticalRowEquivExtendScalars
    {I J R S : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [CommRing R] [CommRing S] (f : R→+*S) (e : (I→R)≃ₗ[R](J→R)) :
    (I→S)≃ₗ[S](J→S) := by
  let A := LinearMap.toMatrix' e.toLinearMap
  let B := LinearMap.toMatrix' e.symm.toLinearMap
  have hBA : B*A=1 := by
    dsimp [A,B]
    rw [←LinearMap.toMatrix'_comp]
    have H : e.symm.toLinearMap.comp e.toLinearMap=LinearMap.id := LinearMap.ext e.symm_apply_apply
    rw [H,LinearMap.toMatrix'_id]
  have hAB : A*B=1 := by
    dsimp [A,B]
    rw [←LinearMap.toMatrix'_comp]
    have H : e.toLinearMap.comp e.symm.toLinearMap=LinearMap.id := LinearMap.ext e.apply_symm_apply
    rw [H,LinearMap.toMatrix'_id]
  have hBAm : (B.map f)*(A.map f)=1 := by
    rw [←Matrix.map_mul,hBA]
    exact f.mapMatrix.map_one
  have hABm : (A.map f)*(B.map f)=1 := by
    rw [←Matrix.map_mul,hAB]
    exact f.mapMatrix.map_one
  exact
    { Matrix.toLin' (A.map f) with
      invFun := Matrix.toLin' (B.map f)
      left_inv := fun x => by
        change Matrix.toLin' (B.map f) (Matrix.toLin' (A.map f) x)=x
        rw [←Matrix.toLin'_mul_apply,hBAm,Matrix.toLin'_one,LinearMap.id_apply]
      right_inv := fun x => by
        change Matrix.toLin' (A.map f) (Matrix.toLin' (B.map f) x)=x
        rw [←Matrix.toLin'_mul_apply,hABm,Matrix.toLin'_one,LinearMap.id_apply] }

theorem critical_row_equiv_extend_scalars_apply
    {I J R S : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [CommRing R] [CommRing S] (f : R→+*S) (e : (I→R)≃ₗ[R](J→R)) (x : I→S) :
    criticalRowEquivExtendScalars f e x=(LinearMap.toMatrix' e.toLinearMap).map f *ᵥ x := rfl

#print axioms critical_row_equiv_extend_scalars_apply
end PPTRank
