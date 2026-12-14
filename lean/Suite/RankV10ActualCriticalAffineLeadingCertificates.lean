import Suite.RankV10ActualCriticalChartNormalizedPolynomialModel
import Suite.RankV10ActualCleanPolynomialStalkPrimitive
import Suite.RankV10ActualCriticalSpanningFromChartCertificates
import Suite.RankV10ActualSegreAffineFirstCoordinatePolynomial
import Suite.RankV10PartialLaurentStalkAsPolynomialPoint
import Suite.RankV10PartialLaurentDomain
import Suite.RankV10ActualAffineKoszulMaximalGlue
namespace PPTRank
set_option maxHeartbeats 2000000
open scoped BigOperators

/-- Both genuine affine primitive certificates for the original
critical crossed-Gram section, on every standard affine intersection.
This closes the local input of the actual Čech–Koszul spanning proof. -/
theorem actual_critical_crossed_gram_affine_leading_certificates
    {I J Q A B E E' : Type}
    [Fintype I] [Fintype J] [Fintype Q] [LinearOrder I] [LinearOrder J] [LinearOrder Q]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (g : CrossGram (fun a b => C a b) Cp)
    (full : ∀ x,(∀ y,C x y=0)→x=0)
    (max : ∀ y,y≠0→Module.finrank ℂ (LinearMap.ker (C.flip y))≤1)
    (critical : Module.finrank ℂ E+2=Module.finrank ℂ A+Module.finrank ℂ B)
    (a : Basis I ℂ A) (b : Basis J ℂ B) (e : Basis Q ℂ E) (i₀ : I)
    (hHyper : ∀ x y,y≠0→C x y=0→a.repr x i₀=0) :
    SegreAffineLeadingPatchPrimitiveCertificate (criticalSegreLaurentEquationList C a b e)
      (segreFirstCoordinate i₀) 0 ∧
    SegreAffineLeadingPatchPrimitiveCertificate (criticalSegreLaurentEquationList C a b e)
      1 (Fintype.card J+1) := by
  classical
  let weights := criticalSegreLaurentEquationList C a b e
  let ℓ (ann : Bool) : SegreLaurentRing I J ℂ := if ann then segreFirstCoordinate i₀ else 1
  let threshold (ann : Bool) : ℕ := if ann then 0 else Fintype.card J+1
  have cert (ann : Bool) : SegreAffineLeadingPatchPrimitiveCertificate weights (ℓ ann) (threshold ann) := by
    intro s t hST i hi j hj n u v c hLeading hCell hDeg hClosed
    let W := SegrePuncturedChartVariables i j
    let U := segreAffineInvertedVariables s t i j
    let S := partialLaurentSubalgebra U (R:=ℂ)
    let AChart := actualSegreAffineLaurentRing s t i j (R:=ℂ)
    let EChart := actualSegreAffineLaurentRingEquivPartial (R:=ℂ) s t i j
    let f := polynomialToPartialLaurent (R:=ℂ) U
    let decode := (AddMonoidAlgebra.mapDomainRingHom ℂ (segreRestrictChartExponents i j)).comp
      (segreLaurentDehomogenize (R:=ℂ) i j)
    let w (k : Q) : MvPolynomial W ℂ :=
      segreActualAffineBilinearPolynomial i j (fun u v => e.coord k (C (a u) (b v)))
    let wS := f ∘ w
    let ell : MvPolynomial W ℂ := if ann then segreChartFirstPolynomial i j i₀ else 1
    let ellS := f ell
    have hW (k : Q) : (wS k : SignedLaurentRing W ℂ)=decode (weights k) :=
      (actual_segre_dehomogenized_bilinear_section_is_affine_polynomial i j
        (fun u v => e.coord k (C (a u) (b v)))).symm
    have hEll : (ellS:SignedLaurentRing W ℂ)=decode (ℓ ann) := by
      cases ann
      · simp [ellS,ell,ℓ,decode]
      · exact (actual_segre_dehomogenized_first_coordinate_is_affine_polynomial (R:=ℂ) i j i₀).symm
    let cc (k : Finset Q) : ↥S := EChart (actualSegreLaurentToAffineRing s t i j u v (c k) (hCell k))
    have hCC (k : Finset Q) : (cc k:SignedLaurentRing W ℂ)=decode (c k) := rfl
    have hDeg' (k : Finset Q) (hk : k.card≠n) : cc k=0 := by
      apply Subtype.ext
      rw [hCC,hDeg k hk,map_zero]
      rfl
    have hClosed' (k : Finset Q) : weightedKoszulDifferential wS cc k=0 := by
      apply Subtype.ext
      change S.val.toRingHom (weightedKoszulDifferential wS cc k)=0
      rw [weighted_koszul_differential_ring_map]
      change weightedKoszulDifferential (fun k => (wS k:SignedLaurentRing W ℂ))
        (fun k => (cc k:SignedLaurentRing W ℂ)) k=0
      simp_rw [hW,hCC]
      change weightedKoszulDifferential (decode∘weights) (decode∘c) k=0
      rw [←weighted_koszul_differential_ring_map,hClosed k,map_zero]
    letI : IsDomain (↥S) := actual_partial_laurent_isDomain U
    obtain ⟨z,hzDegree,hzEq⟩ := actual_affine_koszul_homogeneous_primitives_glue_at_maximals
      wS n (fun k => ellS*cc k) (by
        intro P hP
        let F := Localization.AtPrime P
        let fP := algebraMap (↥S) F
        letI : Algebra (MvPolynomial W ℂ) F := (fP.comp f).toAlgebra
        obtain ⟨p,hp,hStalk⟩ := actual_partial_laurent_stalk_is_polynomial_at_chart_point U P
        let Z := RingHom.ker (MvPolynomial.eval p)
        letI : Z.IsPrime := RingHom.ker_isPrime (MvPolynomial.eval p)
        letI : IsLocalization.AtPrime F Z := hStalk
        have hInj : Function.Injective (algebraMap (MvPolynomial W ℂ) F) := by
          apply IsLocalization.injective (M:=Z.primeCompl) F
          intro x hx
          exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun H => hx (H ▸ Z.zero_mem))
        letI : IsDomain F := IsLocalization.isDomain_of_le_nonZeroDivisors (MvPolynomial W ℂ) (S:=F) (M:=Z.primeCompl)
          (fun x hx => mem_nonZeroDivisors_iff_ne_zero.mpr (fun H => hx (H ▸ Z.zero_mem)))
        letI : CharZero F := ⟨fun x y h => by
          have H : (algebraMap (MvPolynomial W ℂ) F) (x:ℕ)=(algebraMap (MvPolynomial W ℂ) F) (y:ℕ) := by simpa using h
          apply Nat.cast_injective (R:=ℂ)
          have HH := congrArg (MvPolynomial.eval (0:W→ℂ)) (hInj H)
          simpa only [map_natCast] using HH⟩
        let cP := fP ∘ cc
        let wP := fP ∘ wS
        have hd (k : Finset Q) (hk : k.card≠n) : cP k=0 := by simp [cP,hDeg' k hk]
        have hcl (k : Finset Q) : weightedKoszulDifferential wP cP k=0 := by
          rw [←weighted_koszul_differential_ring_map,hClosed' k,map_zero]
        let x := actualSegreChartFirstVector a i j p
        let y := actualSegreChartSecondVector b i j p
        by_cases hZero : C x y=0
        · have hy0 : y≠0 := by
            intro H
            have Hy := actual_segre_chart_second_vector_normalized b i j p
            change b.coord j y=1 at Hy
            rw [H,map_zero] at Hy
            exact zero_ne_one Hy
          have hHyp : a.coord i₀ x=0 := hHyper x y hy0 hZero
          obtain ⟨r,τ,hr,hrt,φ,O,A₀,B₀,hA₀,hEl,hTop,hBottom⟩ :=
            actual_critical_chart_normalized_polynomial_model C Cp g full max critical
              a b e i j i₀ p hZero hHyp
          letI : LinearOrder (Fin r⊕Fin τ) := LinearOrder.lift'
            (Fintype.equivFin (Fin r⊕Fin τ)) (Fintype.equivFin (Fin r⊕Fin τ)).injective
          have hMode : (n < Fintype.card (Fin r) ∧ ell=1) ∨
              criticalAffinePolynomialCoordinateEquivReindexed φ p ell∈Ideal.span
                (Set.range (segreNormalizedCoordinateX (K:=Fin r) (T:=Fin τ))) := by
            cases ann
            · left
              change Fintype.card J+1≤s.card+t.card at hST
              rw [Fintype.card_fin]
              have hdA := Module.finrank_eq_card_basis a
              have hdB := Module.finrank_eq_card_basis b
              have hdE := Module.finrank_eq_card_basis e
              exact ⟨by omega,rfl⟩
            · exact Or.inr hEl
          obtain ⟨z,hz,hEq⟩ := actual_clean_polynomial_chart_has_stalk_koszul_primitive p Z rfl hInj
            φ O w A₀ B₀ hA₀ hTop hBottom n cP hd hcl ell hMode
          refine ⟨z,hz,?_⟩
          intro k
          change weightedKoszulDifferential wP z k=fP (ellS*cc k)
          rw [map_mul]
          exact hEq k
        · have hk : ∃ k,e.coord k (C x y)≠0 := by
            apply Classical.byContradiction
            intro H
            apply hZero
            apply e.repr.injective
            ext k
            rw [map_zero,Finsupp.zero_apply]
            change e.coord k (C x y)=0
            exact Classical.byContradiction fun hn => H ⟨k,hn⟩
          obtain ⟨k,hk⟩ := hk
          have hV : MvPolynomial.eval p (w k)≠0 := by
            rw [actual_segre_affine_bilinear_polynomial_evaluates_source]
            exact hk
          have hU : IsUnit (wP k) := actual_polynomial_stalk_section_unit_when_nonzero (T:=F) p Z rfl _ hV
          obtain ⟨z,hz,hEq⟩ := actual_koszul_unit_equation_gives_all_homogeneous_primitives
            wP k hU n cP hd hcl (fP ellS)
          refine ⟨z,hz,?_⟩
          intro k
          change weightedKoszulDifferential wP z k=fP (ellS*cc k)
          rw [map_mul]
          exact hEq k)
    let v' (k : Finset Q) : SegreLaurentRing I J ℂ := (EChart.symm (z k):AChart)
    refine ⟨v',fun k => (EChart.symm (z k)).2,?_,?_⟩
    · intro k hk
      change ((EChart.symm (z k):AChart):SegreLaurentRing I J ℂ)=0
      rw [hzDegree k hk,map_zero]
      rfl
    · intro k
      let dw (k : Q) : AChart :=
        ⟨segreLaurentDehomogenize i j (weights k),
          segre_laurent_dehomogenize_preserves_actual_chart_support s t i j 1 1
            (weights k) (by
              intro a ha
              obtain ⟨h₁,h₂,h₃,h₄⟩ := segre_laurent_bilinear_section_nonnegative_bidegree _ a ha
              refine ⟨⟨?_,?_,⟨i,hi⟩,⟨j,hj⟩⟩,h₃,h₄⟩
              · intro x hx
                exact False.elim ((not_lt_of_ge (h₁ x)) (by simpa [cechLaurentNegativeSupport] using hx))
              · intro y hy
                exact False.elim ((not_lt_of_ge (h₂ y)) (by simpa [cechLaurentNegativeSupport] using hy)))⟩
      let dc (k : Finset Q) : AChart := actualSegreLaurentToAffineRing s t i j u v (c k) (hCell k)
      have hwA (k : Q) : EChart (dw k)=wS k := Subtype.ext (hW k).symm
      let dl : AChart := EChart.symm ellS
      have heℓ : (dl:SegreLaurentRing I J ℂ)=segreLaurentDehomogenize i j (ℓ ann) := by
        have H (x : AChart) : (EChart x : SignedLaurentRing W ℂ)=
          (AddMonoidAlgebra.mapDomainRingHom ℂ (segreRestrictChartExponents i j)) x.1 := rfl
        let T0 := AddMonoidAlgebra.mapDomainRingHom ℂ (segreRestrictChartExponents i j)
        have hL : segreAffineLaurentCoefficients s t i j (segreLaurentDehomogenize i j (ℓ ann)) := by
          cases ann
          · change segreAffineLaurentCoefficients s t i j
                (segreLaurentDehomogenize i j (1:SegreLaurentRing I J ℂ))
            rw [map_one]
            intro q hq
            change q∈(AddMonoidAlgebra.single (0:SegreLaurentExponent I J) (1:ℂ)).support at hq
            have H0 : q=0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hq)
            subst q
            simp [cechLaurentNegativeSupport]
          · apply segre_laurent_dehomogenize_preserves_actual_chart_support s t i j 1 0
            intro a ha
            obtain ⟨h₁,h₂,h₃,h₄⟩ := (segre_first_coordinate_power_nonzero_and_bidegree
              (R:=ℂ) (J:=J) i₀ 1).2 a (by simpa [ℓ] using ha)
            refine ⟨⟨?_,?_,⟨i,hi⟩,⟨j,hj⟩⟩,by simpa using h₃,h₄⟩
            · intro x h
              exact False.elim ((not_lt_of_ge (h₁ x)) (by simpa [cechLaurentNegativeSupport] using h))
            · intro x h
              exact False.elim ((not_lt_of_ge (h₂ x)) (by simpa [cechLaurentNegativeSupport] using h))
        have H' : dl=(⟨segreLaurentDehomogenize i j (ℓ ann),hL⟩:AChart) := by
          apply EChart.injective
          change EChart (EChart.symm ellS)=_
          rw [EChart.apply_symm_apply]
          exact Subtype.ext hEll
        exact congrArg Subtype.val H'
      have H : weightedKoszulDifferential dw (fun k => EChart.symm (z k)) k=dl*dc k := by
        apply EChart.injective
        change EChart.toRingHom (weightedKoszulDifferential dw (fun k => EChart.symm (z k)) k)=
          EChart.toRingHom (dl*dc k)
        rw [weighted_koszul_differential_ring_map,map_mul]
        change weightedKoszulDifferential (fun k => EChart (dw k))
          (fun k => EChart (EChart.symm (z k))) k=EChart dl*cc k
        simp_rw [hwA,EChart.apply_symm_apply]
        change weightedKoszulDifferential wS z k=EChart (EChart.symm ellS)*cc k
        rw [EChart.apply_symm_apply]
        exact hzEq k
      have H' := congrArg (fun x : AChart => (x:SegreLaurentRing I J ℂ)) H
      change AChart.val.toRingHom (weightedKoszulDifferential dw (fun k => EChart.symm (z k)) k)=_ at H'
      rw [weighted_koszul_differential_ring_map] at H'
      change weightedKoszulDifferential (fun k => segreLaurentDehomogenize i j (weights k)) v' k=
        (dl:SegreLaurentRing I J ℂ)*segreLaurentDehomogenize i j (c k) at H'
      rwa [heℓ,←map_mul] at H'
  exact ⟨cert true,cert false⟩

#print axioms actual_critical_crossed_gram_affine_leading_certificates
end PPTRank
