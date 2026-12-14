import Suite.RankV10ActualCleanCoordinateMatrix
import Suite.RankV10CriticalRowLinearEquivScalarExtension
import Suite.RankV10CriticalStalkBaseEquivBridge
import Suite.RankV10CleanLocalKoszulActualBlockPrimitive
namespace PPTRank
open scoped Matrix

/-- The verified normal polynomial chart gives an actual homogeneous
primitive in the original point stalk.  The affine coordinate change
and the constant output change are both transported through
the actual localization ring, not inserted as boundary assumptions. -/
theorem actual_clean_polynomial_chart_has_stalk_koszul_primitive
    {W K T J S : Type*}
    [Fintype W] [Fintype K] [Fintype T] [Fintype J]
    [DecidableEq W] [DecidableEq K] [DecidableEq T] [DecidableEq J]
    [LinearOrder (K⊕T)] [LinearOrder J]
    [CommRing S] [NoZeroDivisors S] [CharZero S]
    [Algebra (MvPolynomial W ℂ) S]
    (p : W→ℂ) (Q : Ideal (MvPolynomial W ℂ)) [Q.IsPrime] [IsLocalization.AtPrime S Q]
    (hQ : Q=RingHom.ker (MvPolynomial.eval p))
    (inj : Function.Injective (algebraMap (MvPolynomial W ℂ) S))
    (φ : (K⊕T→ℂ)≃ₗ[ℂ](W→ℂ)) (O : (J→ℂ)≃ₗ[ℂ](K⊕T→ℂ))
    (w : J→MvPolynomial W ℂ)
    (A : Matrix K K (MvPolynomial (K⊕T) ℂ)) (B : Matrix T K (MvPolynomial (K⊕T) ℂ))
    (hA : A.map (MvPolynomial.eval 0)=1)
    (hTop : let G := (LinearMap.toMatrix' O.toLinearMap).map MvPolynomial.C *ᵥ
        (fun k => criticalAffinePolynomialCoordinateEquivReindexed φ p (w k))
      ∀ i,G (Sum.inl i)=(A *ᵥ (segreNormalizedCoordinateX (T:=T))) i)
    (hBottom : let G := (LinearMap.toMatrix' O.toLinearMap).map MvPolynomial.C *ᵥ
        (fun k => criticalAffinePolynomialCoordinateEquivReindexed φ p (w k))
      ∀ i,G (Sum.inr i)=(B *ᵥ (segreNormalizedCoordinateX (T:=T))) i)
    (n : ℕ) (c : Finset J→S) (degree : ∀ s,s.card≠n→c s=0)
    (closed : ∀ s,weightedKoszulDifferential (fun k => algebraMap (MvPolynomial W ℂ) S (w k)) c s=0)
    (ell : MvPolynomial W ℂ)
    (mode : (n < Fintype.card K ∧ ell=1) ∨
      criticalAffinePolynomialCoordinateEquivReindexed φ p ell∈Ideal.span
        (Set.range (segreNormalizedCoordinateX (K:=K) (T:=T)))) :
    ∃ e : Finset J→S,(∀ s,s.card+1≠n→e s=0) ∧
      ∀ s,weightedKoszulDifferential (fun k => algebraMap (MvPolynomial W ℂ) S (w k)) e s=
        (algebraMap (MvPolynomial W ℂ) S ell)*c s := by
  classical
  let E := criticalAffinePolynomialCoordinateEquivReindexed φ p
  let f₀ := algebraMap (MvPolynomial W ℂ) S
  let f₁ := f₀.comp E.symm.toRingHom
  let M := Q.primeCompl.map E.toMonoidHom
  letI : Algebra (MvPolynomial (K⊕T) ℂ) S := f₁.toAlgebra
  letI : IsLocalization M S := actual_stalk_localization_transport_base_coordinate_equiv Q.primeCompl E
  have hf (q : MvPolynomial W ℂ) : f₁ (E q)=f₀ q := by simp [f₁]
  have hInject : Function.Injective (algebraMap (MvPolynomial (K⊕T) ℂ) S) :=
    inj.comp E.symm.injective
  have hDet : IsUnit ((A.map f₁).det) := by
    have hEval : MvPolynomial.eval 0 A.det=1 := by
      have H := (MvPolynomial.eval (0:K⊕T→ℂ)).map_det A
      change MvPolynomial.eval 0 A.det=(A.map (MvPolynomial.eval 0)).det at H
      rw [H,hA,Matrix.det_one]
    have hValue : MvPolynomial.eval p (E.symm A.det) ≠ 0 := by
      have H := critical_affine_polynomial_pullback_eval_reindexed φ.toLinearMap p (0:K⊕T→ℂ) (E.symm A.det)
      change MvPolynomial.eval 0 (E (E.symm A.det))=
        MvPolynomial.eval (φ 0+p) (E.symm A.det) at H
      rw [E.apply_symm_apply,map_zero,zero_add,hEval] at H
      rw [←H]
      exact one_ne_zero
    have hUnit := actual_polynomial_stalk_section_unit_when_nonzero (T:=S) p Q hQ _ hValue
    change IsUnit ((f₁.mapMatrix A).det)
    rw [←f₁.map_det]
    exact hUnit
  let rr := criticalRowEquivExtendScalars (f₁.comp MvPolynomial.C) O
  let w' (k : J) := f₀ (w k)
  let x (k : K) := f₁ (segreNormalizedCoordinateX (T:=T) k)
  have hRows (i : K⊕T) :
      (rr w') i=f₁ (((LinearMap.toMatrix' O.toLinearMap).map MvPolynomial.C *ᵥ
        (fun k => E (w k))) i) := by
    rw [critical_row_equiv_extend_scalars_apply,RingHom.map_mulVec]
    have H : (f₁ ∘ (fun k => E (w k)))=w' := funext fun k => hf (w k)
    rw [H]
    rfl
  have hTop' (i : K) : (rr w') (Sum.inl i)=((A.map f₁)*ᵥ x) i := by
    rw [hRows,hTop,RingHom.map_mulVec]
    rfl
  have hBottom' (i : T) : (rr w') (Sum.inr i)=((B.map f₁)*ᵥ x) i := by
    rw [hRows,hBottom,RingHom.map_mulVec]
    rfl
  have hMode : (n < Fintype.card K ∧ f₀ ell=1) ∨ f₀ ell∈Ideal.span (Set.range x) := by
    rcases mode with ⟨h,rfl⟩|h
    · exact Or.inl ⟨h,map_one _⟩
    · right
      have H := Ideal.mem_map_of_mem f₁ h
      rw [Ideal.map_span] at H
      change f₁ (E ell)∈_ at H
      rw [hf] at H
      have hSet : f₁ '' Set.range (segreNormalizedCoordinateX (K:=K) (T:=T))=Set.range x := by
        ext z
        constructor
        · rintro ⟨v,⟨i,rfl⟩,rfl⟩
          exact ⟨i,rfl⟩
        · rintro ⟨i,rfl⟩
          exact ⟨_,⟨i,rfl⟩,rfl⟩
      rwa [hSet] at H
  exact clean_local_koszul_actual_block_primitive M hInject w' rr (A.map f₁) (B.map f₁) hDet
    x (fun _ => rfl) hTop' hBottom' n c degree closed (f₀ ell) hMode

#print axioms actual_clean_polynomial_chart_has_stalk_koszul_primitive
end PPTRank
