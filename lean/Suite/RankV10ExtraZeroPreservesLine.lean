import Suite.RankV10ActualExtraRegularZero
import Suite.RankV10BinaryProductCharts
import Suite.RankV10ProjectiveLineAvoidsFinite
import Suite.RankV10HighDerivativeAvoidsPolynomialFamilies
import Suite.RankV10DerivativeRankOpen
import Suite.RankV10PrescribedCleanNormalProjection
import Suite.RankV10LineQuotientRankLoss
import Suite.RankV10OpenSurjectivityCondition

open scoped InnerProductSpace Matrix Topology
namespace PPTRank
set_option maxHeartbeats 2500000

/-- Construct a quotient retaining all old normal directions and having
an additional regular zero at a nonzero original Gram value, whenever
the reversed affine image has a derivative of rank at least n+2. The
only further step for a global rank contradiction is conservation of
total intersection multiplicity, not genericity or transversality. -/
theorem high_derivative_forces_extra_zero_preserving_projective_line
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A = 3)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (L : A →ₗ[ℂ] ℂ) (hL : Module.finrank ℂ (LinearMap.ker L) = 2)
    (hLine : ∀ x y, x ≠ 0 → y ≠ 0 → L x = 0 → C x y ≠ 0)
    (p : A × B)
    (hr : Module.finrank ℂ B + 2 ≤ Module.finrank ℂ (LinearMap.range
      (productBilinearDifferential C p.1 p.2))) :
    ∃ (Q : E →ₗ[ℂ] (Fin (Module.finrank ℂ B + 1) → ℂ)) (u : A × B),
      C u.1 u.2 ≠ 0 ∧ Q (C u.1 u.2) = 0 ∧
      Function.Surjective (Q.comp (productBilinearDifferential C u.1 u.2)) ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → C x y = 0 →
        Disjoint (LinearMap.ker Q) (LinearMap.range (productBilinearDifferential C x y))) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → L x = 0 → Q (C x y) ≠ 0 := by
  classical
  obtain ⟨I,instI,P,instP,F,hParam,hZero,hcover⟩ :=
    actual_old_derivative_cones_low_parameter C Cp g hA htwo
  letI : Fintype I := instI
  letI (i : I) : Fintype (P i) := instP i
  let n := Module.finrank ℂ B
  let K := LinearMap.ker L
  let a := Module.finBasisOfFinrankEq ℂ K hL
  let b := Module.finBasis ℂ B
  let e := Module.finBasis ℂ E
  have hCoords {W : Type} [AddCommGroup W] [Module ℂ W]
      (S : E →ₗ[ℂ] W) {J : Type} [Fintype J] (f : Basis J ℂ W)
      (x : K) (y : B) (k : J) :
      f.equivFun (S (C x y)) k =
        ∑ i : Fin 2, ∑ j : Fin n,
          (a.equivFun x i) * (b.equivFun y j) * f.equivFun (S (C (a i) (b j))) k := by
    have hx : (∑ i : Fin 2, a.equivFun x i • (a i : A)) = (x : A) :=
      congrArg K.subtype (a.sum_equivFun x) |>.trans rfl
    have hy : (∑ j : Fin n, b.equivFun y j • b j) = y := b.sum_equivFun y
    conv_lhs => rw [← hx, ← hy]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  let I' : I ⊕ BinaryProductChartIndex n → Type
    | Sum.inl l => P l
    | Sum.inr c => Unit ⊕ BinaryProductChartVariables c
  letI (l) : Fintype (I' l) := by
    cases l with
    | inl l => exact instP l
    | inr c => change Fintype (Unit ⊕ BinaryProductChartVariables c); infer_instance
  let bil (i : Fin 2) (j : Fin n) (k : Fin (Module.finrank ℂ E)) :=
    e.equivFun (C (a i) (b j)) k
  let F' (l : I ⊕ BinaryProductChartIndex n) (k : Fin (Module.finrank ℂ E)) :
      MvPolynomial (I' l) ℂ :=
    match l with
    | Sum.inl s => F s k
    | Sum.inr c => MvPolynomial.X (Sum.inl ()) *
        MvPolynomial.rename Sum.inr (binaryProductChart bil c k)
  let m := Module.finrank ℂ B + 2
  let H := {p : A × B | m ≤ Module.finrank ℂ (LinearMap.range
    (productBilinearDifferential C p.1 p.2))}
  have hH : H ∈ 𝓝 p := (higher_rank_gram_differential_is_open C m).mem_nhds hr
  have hsmall (i : I ⊕ BinaryProductChartIndex n) : Fintype.card (I' i) < m := by
    cases i with
    | inl l =>
      change Fintype.card (P l) < m
      have h := hParam l
      dsimp only [m]
      omega
    | inr c =>
      change Fintype.card (Unit ⊕ BinaryProductChartVariables c) < m
      rw [Fintype.card_sum,Fintype.card_unit,binary_product_chart_card]
      dsimp only [n,m]
      omega
  obtain ⟨u,hu,hEscape⟩ :=
    high_gram_derivative_image_escapes_lower_parameter_families C e p m hr I' F' hsmall H hH
  let z := C u.1 u.2
  have hz : z ≠ 0 := by
    intro h
    obtain ⟨i,t,hzero⟩ := hZero
    apply hEscape (Sum.inl i) t
    change e.equivFun z = _
    rw [h,hzero,map_zero]
  have hnormal (x : A) (y : B) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : C x y = 0) :
      z ∉ LinearMap.range (productBilinearDifferential C x y) := by
    intro h
    obtain ⟨i,t,he⟩ := hcover x y hx hy hxy z h
    exact hEscape (Sum.inl i) t he
  have hLineImage (x : K) (y : B) : C x y ≠ z := by
    intro he
    have hnon : e.equivFun (C x y) ≠ 0 := by
      rw [he]
      exact fun h => hz (e.equivFun.injective (by simpa using h))
    obtain ⟨c,t,ht⟩ := binary_product_affine_charts_cover bil (a.equivFun x) (b.equivFun y)
      (e.equivFun (C x y)) hnon (by simpa [bil] using hCoords LinearMap.id e x y)
    apply hEscape (Sum.inr c) t
    change e.equivFun z = _
    rw [← he]
    exact ht
  let Z := Submodule.span ℂ {z}
  let T := Z.mkQ
  have hTline (x : A) (y : B) (hx : x ≠ 0) (hy : y ≠ 0) (hLx : L x = 0) :
      T (C x y) ≠ 0 := by
    intro h
    have hw : C x y ∈ Z := (Submodule.Quotient.mk_eq_zero Z).mp h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hw
    have hr0 : r ≠ 0 := by
      intro hh
      exact hLine x y hx hy hLx (by simpa [hh] using hr.symm)
    apply hLineImage ⟨x,LinearMap.mem_ker.mpr hLx⟩ (r⁻¹ • y)
    change C x (r⁻¹ • y) = z
    rw [map_smul,← hr,smul_smul,inv_mul_cancel₀ hr0,one_smul]
  have hT (x : A) (y : B) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : C x y = 0) :
      Disjoint (LinearMap.ker T) (LinearMap.range (productBilinearDifferential C x y)) := by
    apply Submodule.disjoint_def.mpr
    intro w hw hr
    rw [Submodule.ker_mkQ] at hw
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hw
    by_cases ha0 : a = 0
    · simpa only [ha0,zero_smul] using ha.symm
    · exact False.elim (hnormal x y hx hy hxy
        ((Submodule.smul_mem_iff _ ha0).mp (ha ▸ hr)))
  let D := productBilinearDifferential C u.1 u.2
  have hD : Module.finrank ℂ B + 1 ≤ Module.finrank ℂ (LinearMap.range (T.comp D)) := by
    have he := line_quotient_loses_at_most_one_rank D z hz
    change Module.finrank ℂ B + 2 ≤ Module.finrank ℂ (LinearMap.range D) at hu
    change Module.finrank ℂ (LinearMap.range D) ≤ Module.finrank ℂ (LinearMap.range (T.comp D)) + 1 at he
    omega
  let f := Module.finBasis ℂ (E ⧸ Z)
  obtain ⟨G,hG,hOpen⟩ := prescribed_source_surjectivity_is_open_condition (T.comp D)
    (Module.finrank ℂ B + 1) hD f
  let bilT (i : Fin 2) (j : Fin n) (k : Fin (Module.finrank ℂ (E ⧸ Z))) :=
    f.equivFun (T (C (a i) (b j))) k
  obtain ⟨Gline,hGline,hGood⟩ := polynomial_open_projection_preserves_binary_products bilT
  obtain ⟨M,hM,hDis⟩ := prescribed_preprojection_preserves_all_clean_normal_images
    C Cp g hA htwo T hT (G*Gline) (mul_ne_zero hG hGline)
  have hM' : MvPolynomial.eval M G ≠ 0 ∧ MvPolynomial.eval M Gline ≠ 0 := by
    rw [map_mul] at hM
    exact mul_ne_zero_iff.mp hM
  let Q := ((Matrix.of (fun i j => M (i,j))).mulVecLin.comp f.equivFun.toLinearMap).comp T
  have hQz : Q z = 0 := by
    have ht : T z = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr (Submodule.mem_span_singleton_self z)
    simp [Q,ht]
  refine ⟨Q,u,hz,hQz,hOpen M hM'.1,hDis,fun x y hx hy hLx hQ => ?_⟩
  let x' : K := ⟨x,LinearMap.mem_ker.mpr hLx⟩
  have hNon : f.equivFun (T (C x y)) ≠ 0 := fun h =>
    hTline x y hx hy hLx (f.equivFun.injective (by simpa using h))
  obtain ⟨r,hr⟩ := hGood M hM'.2 (a.equivFun x') (b.equivFun y)
    (f.equivFun (T (C x y))) hNon (hCoords T f x' y)
  exact hr (congrFun hQ r)

#print axioms high_derivative_forces_extra_zero_preserving_projective_line
end PPTRank
