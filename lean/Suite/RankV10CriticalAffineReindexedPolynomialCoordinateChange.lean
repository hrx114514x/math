import Suite.RankV10CriticalAffinePolynomialCoordinateChange
namespace PPTRank
open scoped BigOperators

private theorem critical_coord_expansion_reindexed {W : Type*} [Fintype W] [DecidableEq W] (x : W→ℂ) :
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
noncomputable def criticalAffinePolynomialPullbackReindexed
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : (V→ℂ)→ₗ[ℂ](W→ℂ)) (b : W→ℂ) : MvPolynomial W ℂ→+*MvPolynomial V ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i =>
    (∑ j,MvPolynomial.C (A (criticalCoordUnit j) i)*MvPolynomial.X j)+MvPolynomial.C (b i)

theorem critical_affine_polynomial_pullback_eval_reindexed
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : (V→ℂ)→ₗ[ℂ](W→ℂ)) (b : W→ℂ) (x : V→ℂ) (p : MvPolynomial W ℂ) :
    MvPolynomial.eval x (criticalAffinePolynomialPullbackReindexed A b p)=
      MvPolynomial.eval (A x+b) p := by
  have H : (MvPolynomial.eval x).comp (criticalAffinePolynomialPullbackReindexed A b)=
      MvPolynomial.eval (A x+b) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [RingHom.comp_apply,criticalAffinePolynomialPullbackReindexed]
    · intro i
      simp only [RingHom.comp_apply,criticalAffinePolynomialPullbackReindexed,MvPolynomial.eval₂Hom_X',
        map_add,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,Pi.add_apply]
      have H := congrFun (congrArg A (critical_coord_expansion_reindexed x)) i
      simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] at H
      rw [←H]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
  exact congrArg (fun f : MvPolynomial W ℂ→+*ℂ => f p) H

/-- The actual affine linear pullback is invertible, not an assumed
formal change of the local degree or of the ideal. -/
noncomputable def criticalAffinePolynomialCoordinateEquivReindexed
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : (V→ℂ)≃ₗ[ℂ](W→ℂ)) (b : W→ℂ) : MvPolynomial W ℂ≃+*MvPolynomial V ℂ := by
  let f := criticalAffinePolynomialPullbackReindexed A.toLinearMap b
  let g := criticalAffinePolynomialPullbackReindexed A.symm.toLinearMap (-(A.symm b))
  refine RingEquiv.ofBijective f ⟨?_,?_⟩
  · have H (p : MvPolynomial W ℂ) : g (f p)=p := by
      apply MvPolynomial.funext
      intro x
      change MvPolynomial.eval x (criticalAffinePolynomialPullbackReindexed A.symm.toLinearMap (-(A.symm b))
        (criticalAffinePolynomialPullbackReindexed A.toLinearMap b p))=_
      rw [critical_affine_polynomial_pullback_eval_reindexed,critical_affine_polynomial_pullback_eval_reindexed]
      congr 2
      change A (A.symm x + -(A.symm b))+b=x
      simp
    exact Function.LeftInverse.injective H
  · intro p
    refine ⟨g p,?_⟩
    apply MvPolynomial.funext
    intro x
    change MvPolynomial.eval x (criticalAffinePolynomialPullbackReindexed A.toLinearMap b
      (criticalAffinePolynomialPullbackReindexed A.symm.toLinearMap (-(A.symm b)) p))=_
    rw [critical_affine_polynomial_pullback_eval_reindexed,critical_affine_polynomial_pullback_eval_reindexed]
    congr 2
    change A.symm (A x+b)+ -(A.symm b)=x
    simp


#print axioms criticalAffinePolynomialCoordinateEquivReindexed
end PPTRank
