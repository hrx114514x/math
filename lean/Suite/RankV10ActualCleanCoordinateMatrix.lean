import Suite.RankV10ActualSegrePolynomialNormalMatrix
import Suite.RankV10CriticalAffineReindexedPolynomialCoordinateChange
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace PPTRank
open scoped Matrix BigOperators

/-- Normal coordinate vector in the literal affine polynomial ring. -/
noncomputable def segreNormalizedCoordinateX {K T : Type*} (k : K) : MvPolynomial (K⊕T) ℂ :=
  MvPolynomial.X (Sum.inl k)

/-- Actual clean model after an affine input coordinate change and
constant output row change. Its top Jacobian at the zero is the
identity and each true equation is an entry of (A x,B x). -/
theorem actual_clean_normal_coordinate_polynomial_blocks
    {W K T J U V E : Type*} [Fintype W] [Fintype K] [Fintype T] [Fintype J]
    [DecidableEq W] [DecidableEq K] [DecidableEq T] [DecidableEq J]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E]
    (C : U→ₗ[ℂ] V→ₗ[ℂ] E) (L : E→ₗ[ℂ](J→ℂ))
    (O : (J→ℂ)≃ₗ[ℂ](K⊕T→ℂ))
    (φ : (K⊕T→ℂ)≃ₗ[ℂ](W→ℂ)) (p : W→ℂ)
    (x₀ : U) (y₀ : V) (a : K→U) (b : K→V) (v : T→V)
    (hZero : C x₀ y₀=0) (hTangent : ∀ k,C x₀ (v k)=0)
    (hJac : ∀ i j : K,(O (L (C (a j) y₀+C x₀ (b j)))) (Sum.inl i)=
      if i=j then (1:ℂ) else 0)
    (w : J→MvPolynomial W ℂ)
    (hEval : ∀ z : K⊕T→ℂ,∀ k : J,
      MvPolynomial.eval (φ z+p) (w k) =
        L (C (x₀+∑ i,z (Sum.inl i) • a i)
          (y₀+(∑ i,z (Sum.inl i) • b i)+∑ i,z (Sum.inr i) • v i)) k) :
    ∃ A : Matrix K K (MvPolynomial (K⊕T) ℂ),∃ B : Matrix T K (MvPolynomial (K⊕T) ℂ),
      A.map (MvPolynomial.eval 0)=1 ∧
      let G := (LinearMap.toMatrix' O.toLinearMap).map MvPolynomial.C *ᵥ
        (fun k => criticalAffinePolynomialCoordinateEquivReindexed φ p (w k))
      (∀ i,G (Sum.inl i)=(A *ᵥ (segreNormalizedCoordinateX (T:=T))) i) ∧
      (∀ i,G (Sum.inr i)=(B *ᵥ (segreNormalizedCoordinateX (T:=T))) i) := by
  classical
  let l (i : K⊕T) : E→ₗ[ℂ] ℂ := (LinearMap.proj i).comp (O.toLinearMap.comp L)
  let P (i : K⊕T) (j : K) : MvPolynomial (K⊕T) ℂ :=
    actualSegreNormalCoefficient C (l i) x₀ y₀ a b v j
  let A : Matrix K K (MvPolynomial (K⊕T) ℂ) := fun i j => P (Sum.inl i) j
  let B : Matrix T K (MvPolynomial (K⊕T) ℂ) := fun i j => P (Sum.inr i) j
  refine ⟨A,B,?_,?_⟩
  · ext i j
    change MvPolynomial.eval 0 (P (Sum.inl i) j)=(1 : Matrix K K ℂ) i j
    dsimp [P]
    rw [actual_segre_normal_coefficient_eval_origin]
    exact (hJac i j).trans Matrix.one_apply.symm
  · let H := criticalAffinePolynomialCoordinateEquivReindexed φ p
    let G := (LinearMap.toMatrix' O.toLinearMap).map MvPolynomial.C *ᵥ (fun k => H (w k))
    have hG (i : K⊕T) :
        G i=∑ j,segreNormalizedCoordinateX j*P i j := by
      apply MvPolynomial.funext
      intro z
      have hRight := actual_segre_polynomial_factored_normal_evaluates_original C (l i) x₀ y₀ a b v
        hZero hTangent z
      change MvPolynomial.eval z (G i)=_
      change MvPolynomial.eval z (G i)=MvPolynomial.eval z
        (∑ j,MvPolynomial.X (Sum.inl j)*actualSegreNormalCoefficient C (l i) x₀ y₀ a b v j)
      rw [hRight]
      have hE (k : J) :
          MvPolynomial.eval z (H (w k))=MvPolynomial.eval (φ z+p) (w k) :=
        critical_affine_polynomial_pullback_eval_reindexed _ _ _ _
      have H' := RingHom.map_mulVec (MvPolynomial.eval z)
        ((LinearMap.toMatrix' O.toLinearMap).map MvPolynomial.C) (fun k => H (w k)) i
      change MvPolynomial.eval z (G i)=_ at H'
      rw [H']
      have hM : ((LinearMap.toMatrix' O.toLinearMap).map MvPolynomial.C).map (MvPolynomial.eval z)=
          LinearMap.toMatrix' O.toLinearMap := by ext u v; simp
      rw [hM]
      have hVec : (fun k => MvPolynomial.eval z (H (w k)))=
          L (C (x₀+∑ i,z (Sum.inl i) • a i)
            (y₀+(∑ i,z (Sum.inl i) • b i)+∑ i,z (Sum.inr i) • v i)) := by
        funext k
        exact (hE k).trans (hEval z k)
      change (LinearMap.toMatrix' O.toLinearMap *ᵥ
        (fun k => MvPolynomial.eval z (H (w k)))) i=_
      rw [hVec]
      change Matrix.toLin' (LinearMap.toMatrix' O.toLinearMap)
        (L (C (x₀+∑ i,z (Sum.inl i) • a i)
          (y₀+(∑ i,z (Sum.inl i) • b i)+∑ i,z (Sum.inr i) • v i))) i=_
      rw [Matrix.toLin'_toMatrix'] <;> rfl
    constructor
    · intro i
      change G (Sum.inl i)=_
      rw [hG]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    · intro i
      change G (Sum.inr i)=_
      rw [hG]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

#print axioms actual_clean_normal_coordinate_polynomial_blocks
end PPTRank
