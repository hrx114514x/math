import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite
namespace PPTRank
open scoped BigOperators

def criticalCoordUnit {W : Type*} [DecidableEq W] (i : W) : W→ℂ :=
  fun j => if j=i then 1 else 0

private theorem critical_coord_expansion {W : Type*} [Fintype W] [DecidableEq W] (x : W→ℂ) :
    (∑ i,x i • criticalCoordUnit i)=x := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,criticalCoordUnit]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h; simp [Ne.symm h]
  · simp

/-- Affine coordinate pullback at the actual polynomial level, for
translation of a closed chart point and a linear tangent-normal basis
change. -/
noncomputable def criticalAffinePolynomialPullback
    {W : Type*} [Fintype W] [DecidableEq W]
    (A : (W→ℂ)→ₗ[ℂ](W→ℂ)) (b : W→ℂ) : MvPolynomial W ℂ→+*MvPolynomial W ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i =>
    (∑ j,MvPolynomial.C (A (criticalCoordUnit j) i)*MvPolynomial.X j)+MvPolynomial.C (b i)

theorem critical_affine_polynomial_pullback_eval
    {W : Type*} [Fintype W] [DecidableEq W]
    (A : (W→ℂ)→ₗ[ℂ](W→ℂ)) (b x : W→ℂ) (p : MvPolynomial W ℂ) :
    MvPolynomial.eval x (criticalAffinePolynomialPullback A b p)=
      MvPolynomial.eval (A x+b) p := by
  have H : (MvPolynomial.eval x).comp (criticalAffinePolynomialPullback A b)=
      MvPolynomial.eval (A x+b) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [RingHom.comp_apply,criticalAffinePolynomialPullback]
    · intro i
      simp only [RingHom.comp_apply,criticalAffinePolynomialPullback,MvPolynomial.eval₂Hom_X',
        map_add,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,Pi.add_apply]
      have H := congrFun (congrArg A (critical_coord_expansion x)) i
      simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] at H
      rw [←H]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
  exact congrArg (fun f : MvPolynomial W ℂ→+*ℂ => f p) H

/-- The actual affine linear pullback is invertible, not an assumed
formal change of the local degree or of the ideal. -/
noncomputable def criticalAffinePolynomialCoordinateEquiv
    {W : Type*} [Fintype W] [DecidableEq W]
    (A : (W→ℂ)≃ₗ[ℂ](W→ℂ)) (b : W→ℂ) : MvPolynomial W ℂ≃+*MvPolynomial W ℂ := by
  let f := criticalAffinePolynomialPullback A.toLinearMap b
  let g := criticalAffinePolynomialPullback A.symm.toLinearMap (-(A.symm b))
  refine RingEquiv.ofBijective f ⟨?_,?_⟩
  · have H (p : MvPolynomial W ℂ) : g (f p)=p := by
      apply MvPolynomial.funext
      intro x
      change MvPolynomial.eval x (criticalAffinePolynomialPullback A.symm.toLinearMap (-(A.symm b))
        (criticalAffinePolynomialPullback A.toLinearMap b p))=_
      rw [critical_affine_polynomial_pullback_eval,critical_affine_polynomial_pullback_eval]
      congr 2
      change A (A.symm x + -(A.symm b))+b=x
      simp
    exact Function.LeftInverse.injective H
  · intro p
    refine ⟨g p,?_⟩
    apply MvPolynomial.funext
    intro x
    change MvPolynomial.eval x (criticalAffinePolynomialPullback A.toLinearMap b
      (criticalAffinePolynomialPullback A.symm.toLinearMap (-(A.symm b)) p))=_
    rw [critical_affine_polynomial_pullback_eval,critical_affine_polynomial_pullback_eval]
    congr 2
    change A.symm (A x+b)+ -(A.symm b)=x
    simp

#print axioms critical_affine_polynomial_pullback_eval
#print axioms criticalAffinePolynomialCoordinateEquiv
end PPTRank
