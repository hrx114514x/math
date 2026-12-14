import Suite.RankV10ActualCriticalNormalGeometry
import Suite.RankV10AffineCleanNormalTargetSplitting
import Suite.RankV10ActualCleanCoordinateMatrix
import Suite.RankV10ActualProjectiveChartAffineDisplacement
import Suite.RankV10CriticalAffineHyperplaneNormalIdeal
namespace PPTRank
open scoped Matrix BigOperators

/-- At every genuine critical crossed-Gram zero, the *literal affine
polynomial equations* admit the clean normal block.  The alleged first
hyperplane lies in the true normal ideal after the same affine change.
Both coordinate changes are honest finite-dimensional equivalences. -/
theorem actual_critical_chart_normalized_polynomial_model
    {I J Q A B E E' : Type}
    [Fintype I] [Fintype J] [Fintype Q] [DecidableEq I] [DecidableEq J] [DecidableEq Q]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (g : CrossGram (fun a b => C a b) Cp)
    (full : ∀ x,(∀ y,C x y=0)→x=0)
    (max : ∀ y,y≠0→Module.finrank ℂ (LinearMap.ker (C.flip y))≤1)
    (critical : Module.finrank ℂ E+2=Module.finrank ℂ A+Module.finrank ℂ B)
    (a : Basis I ℂ A) (b : Basis J ℂ B) (e : Basis Q ℂ E)
    (i : I) (j : J) (i₀ : I) (p : SegrePuncturedChartVariables i j→ℂ)
    (hZero : C (actualSegreChartFirstVector a i j p) (actualSegreChartSecondVector b i j p)=0)
    (hHyperplane : a.coord i₀ (actualSegreChartFirstVector a i j p)=0) :
    ∃ r t : ℕ, Module.finrank ℂ A≤r ∧ r+t=Module.finrank ℂ E ∧
      ∃ φ : (Fin r⊕Fin t→ℂ)≃ₗ[ℂ](SegrePuncturedChartVariables i j→ℂ),
      ∃ O : (Q→ℂ)≃ₗ[ℂ](Fin r⊕Fin t→ℂ),
      ∃ A₀ : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r⊕Fin t) ℂ),
      ∃ B₀ : Matrix (Fin t) (Fin r) (MvPolynomial (Fin r⊕Fin t) ℂ),
      A₀.map (MvPolynomial.eval 0)=1 ∧
      (criticalAffinePolynomialCoordinateEquivReindexed φ p (segreChartFirstPolynomial i j i₀)∈
        Ideal.span (Set.range (segreNormalizedCoordinateX (K:=Fin r) (T:=Fin t)))) ∧
      let w (k : Q) := segreActualAffineBilinearPolynomial i j (fun u v => e.coord k (C (a u) (b v)))
      let G := (LinearMap.toMatrix' O.toLinearMap).map MvPolynomial.C *ᵥ
        (fun k => criticalAffinePolynomialCoordinateEquivReindexed φ p (w k))
      (∀ i,G (Sum.inl i)=(A₀ *ᵥ (segreNormalizedCoordinateX (T:=Fin t))) i) ∧
      (∀ i,G (Sum.inr i)=(B₀ *ᵥ (segreNormalizedCoordinateX (T:=Fin t))) i) := by
  classical
  let x₀ := actualSegreChartFirstVector a i j p
  let y₀ := actualSegreChartSecondVector b i j p
  let X := LinearMap.ker (a.coord i)
  let Y := LinearMap.ker (b.coord j)
  obtain ⟨T,N,hT,hTN,hND,hJ,hDim,hRank⟩ :=
    critical_crossed_gram_actual_normal_chart_geometry C Cp g full max critical x₀ y₀
      (a.coord i) (b.coord j) (actual_segre_chart_first_vector_normalized a i j p)
      (actual_segre_chart_second_vector_normalized b i j p) hZero
  let r := Module.finrank ℂ (X×N)
  let t := Module.finrank ℂ T
  let J₀ := segreSeparatedNormalMatrix C X N x₀ y₀ 0
  obtain ⟨L,V,F,hV,hF,hFdim⟩ := clean_normal_target_has_identity_block_splitting J₀ hJ
  have hTV : Module.finrank ℂ V=t := by
    change Module.finrank ℂ V=Module.finrank ℂ T
    change r+Module.finrank ℂ V=Module.finrank ℂ E at hFdim
    change r+Module.finrank ℂ T=Module.finrank ℂ E at hDim
    omega
  let α := Module.finBasis ℂ (X×N)
  let β := Module.finBasis ℂ T
  let γ : Basis (Fin t) ℂ V := (Module.finBasis ℂ V).reindex (finCongr hTV)
  let chartXY : (SegrePuncturedChartVariables i j→ℂ)≃ₗ[ℂ](X×Y) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ).trans
      ((segrePuncturedCoordinateSpaceEquiv a i).prodCongr (segrePuncturedCoordinateSpaceEquiv b j))
  let splitY := submoduleDirectSumCoordinateEquiv N T Y hTN hND
  let G₀ : (Fin r⊕Fin t→ℂ)≃ₗ[ℂ](X×Y) :=
    (((LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ).trans
      (α.equivFun.symm.prodCongr β.equivFun.symm)).trans
      (LinearEquiv.prodAssoc ℂ X N T)).trans ((LinearEquiv.refl ℂ X).prodCongr splitY)
  let φ : (Fin r⊕Fin t→ℂ)≃ₗ[ℂ](SegrePuncturedChartVariables i j→ℂ) :=
    G₀.trans chartXY.symm
  let O : (Q→ℂ)≃ₗ[ℂ](Fin r⊕Fin t→ℂ) :=
    (((e.equivFun.symm.trans F).trans (α.equivFun.prodCongr γ.equivFun)).trans
      (LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ).symm)
  let a₁ (k : Fin r) : A := (α k).1
  let b₁ (k : Fin r) : B := (α k).2
  let v₁ (k : Fin t) : B := β k
  have hTJ (k : Fin t) : C x₀ (v₁ k)=0 := by
    have hv : (v₁ k:B)∈T := (β k).2
    rw [hT] at hv
    exact hv.1
  have hA₁ (z : Fin r⊕Fin t→ℂ) :
      actualSegreChartFirstVector a i j (φ z+p)=x₀+∑ k,z (Sum.inl k) • a₁ k := by
    have H := (actual_segre_projective_chart_affine_displacement a b i j (φ z) p).1
    rw [H]
    have Hφ := congrArg (fun z : X×Y => (z.1:A)) (chartXY.apply_symm_apply (G₀ z))
    change ((segrePuncturedCoordinateSpaceEquiv a i (fun k => φ z (Sum.inl k))):A)=
      (α.equivFun.symm (fun k => z (Sum.inl k))).1 at Hφ
    rw [Hφ,α.equivFun_symm_apply]
    -- Both maps in the last line are literal linear projections.
    let L := X.subtype.comp (LinearMap.fst ℂ X N)
    change x₀+L (∑ k,z (Sum.inl k) • α k)=_
    rw [map_sum]
    simp only [map_smul]
    rfl
  have hB₁ (z : Fin r⊕Fin t→ℂ) :
      actualSegreChartSecondVector b i j (φ z+p)=
        y₀+(∑ k,z (Sum.inl k) • b₁ k)+∑ k,z (Sum.inr k) • v₁ k := by
    have H := (actual_segre_projective_chart_affine_displacement a b i j (φ z) p).2
    rw [H]
    have Hφ := congrArg (fun z : X×Y => (z.2:B)) (chartXY.apply_symm_apply (G₀ z))
    change ((segrePuncturedCoordinateSpaceEquiv b j (fun k => φ z (Sum.inr k))):B)=
      (splitY ((α.equivFun.symm (fun k => z (Sum.inl k))).2,
        β.equivFun.symm (fun k => z (Sum.inr k))):B) at Hφ
    rw [Hφ,submodule_direct_sum_coordinate_equiv_apply,α.equivFun_symm_apply,β.equivFun_symm_apply]
    let L := N.subtype.comp (LinearMap.snd ℂ X N)
    change y₀+(L (∑ k,z (Sum.inl k) • α k)+T.subtype (∑ k,z (Sum.inr k) • β k))=_
    simp only [map_sum,map_smul]
    exact (add_assoc _ _ _).symm
  have hO (i j : Fin r) :
      (O (e.equivFun (C (a₁ j) y₀+C x₀ (b₁ j)))) (Sum.inl i)=if i=j then (1:ℂ) else 0 := by
    have H : C (a₁ j) y₀+C x₀ (b₁ j)=J₀ (α j) := by
      change _=C (a₁ j) (y₀+0)+C x₀ (b₁ j)
      rw [add_zero]
    rw [H]
    change ((LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ).symm
      ((α.equivFun.prodCongr γ.equivFun) (F (e.equivFun.symm (e.equivFun (J₀ (α j))))))) (Sum.inl i)=_
    rw [LinearEquiv.symm_apply_apply,hF]
    simp [LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl,Basis.equivFun_apply,Basis.repr_self_apply,Finsupp.single_apply,eq_comm]
  let w (k : Q) := segreActualAffineBilinearPolynomial i j (fun u v => e.coord k (C (a u) (b v)))
  have hEval (z : Fin r⊕Fin t→ℂ) (k : Q) :
      MvPolynomial.eval (φ z+p) (w k)=
        e.equivFun (C (x₀+∑ i,z (Sum.inl i) • a₁ i)
          (y₀+(∑ i,z (Sum.inl i) • b₁ i)+∑ i,z (Sum.inr i) • v₁ i)) k := by
    rw [actual_segre_affine_bilinear_polynomial_evaluates_source,hA₁,hB₁]
    rfl
  obtain ⟨A₀,B₀,hA₀,hAB⟩ := actual_clean_normal_coordinate_polynomial_blocks C
    e.equivFun.toLinearMap O φ p x₀ y₀ a₁ b₁ v₁ hZero hTJ hO w hEval
  refine ⟨r,t,hRank,hDim,φ,O,A₀,B₀,hA₀,?_,hAB⟩
  let Eφ := criticalAffinePolynomialCoordinateEquivReindexed φ p
  have hEll : Eφ (segreChartFirstPolynomial (R:=ℂ) i j i₀)=
      MvPolynomial.C (a.coord i₀ x₀)+∑ k,segreNormalizedCoordinateX (T:=Fin t) k*
        MvPolynomial.C (a.coord i₀ (a₁ k)) := by
    apply MvPolynomial.funext
    intro z
    change MvPolynomial.eval z (criticalAffinePolynomialPullbackReindexed φ.toLinearMap p
      (segreChartFirstPolynomial (R:=ℂ) i j i₀))=_
    rw [critical_affine_polynomial_pullback_eval_reindexed]
    have HE :
        MvPolynomial.eval (φ z+p) (segreChartFirstPolynomial (R:=ℂ) i j i₀)=
        a.coord i₀ (actualSegreChartFirstVector a i j (φ z+p)) := by
      rw [Basis.coord_apply,actual_segre_chart_first_vector_coordinate]
      by_cases hi : i₀=i <;> simp [segreChartFirstPolynomial,hi]
    change MvPolynomial.eval (φ z+p) (segreChartFirstPolynomial (R:=ℂ) i j i₀)=_
    rw [HE,hA₁]
    simp only [map_add,map_sum,map_mul,MvPolynomial.eval_C,segreNormalizedCoordinateX,
      MvPolynomial.eval_X,map_smul,smul_eq_mul]
  rw [hEll]
  exact critical_local_affine_hyperplane_in_normal_coordinate_ideal (a.coord i₀) x₀ hHyperplane a₁

#print axioms actual_critical_chart_normalized_polynomial_model
end PPTRank
