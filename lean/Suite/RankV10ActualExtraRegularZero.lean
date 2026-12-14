import Suite.RankV10ActualOldNormalConeCharts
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
theorem high_derivative_forces_actual_extra_regular_zero
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A = 3)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (p : A × B)
    (hr : Module.finrank ℂ B + 2 ≤ Module.finrank ℂ (LinearMap.range
      (productBilinearDifferential C p.1 p.2))) :
    ∃ (Q : E →ₗ[ℂ] (Fin (Module.finrank ℂ B + 1) → ℂ)) (u : A × B),
      C u.1 u.2 ≠ 0 ∧ Q (C u.1 u.2) = 0 ∧
      Function.Surjective (Q.comp (productBilinearDifferential C u.1 u.2)) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → C x y = 0 →
        Disjoint (LinearMap.ker Q) (LinearMap.range (productBilinearDifferential C x y)) := by
  classical
  obtain ⟨I,instI,P,instP,F,hParam,hZero,hcover⟩ :=
    actual_old_derivative_cones_low_parameter C Cp g hA htwo
  letI : Fintype I := instI
  letI (i : I) : Fintype (P i) := instP i
  let m := Module.finrank ℂ B + 2
  let H := {p : A × B | m ≤ Module.finrank ℂ (LinearMap.range
    (productBilinearDifferential C p.1 p.2))}
  have hH : H ∈ 𝓝 p := (higher_rank_gram_differential_is_open C m).mem_nhds hr
  have hsmall (i : I) : Fintype.card (P i) < m := by
    have h := hParam i
    dsimp only [m]
    omega
  let e := Module.finBasis ℂ E
  obtain ⟨u,hu,hEscape⟩ :=
    high_gram_derivative_image_escapes_lower_parameter_families C e p m hr P F hsmall H hH
  let z := C u.1 u.2
  have hz : z ≠ 0 := by
    intro h
    obtain ⟨i,t,hzero⟩ := hZero
    apply hEscape i t
    change e.equivFun z = _
    rw [h,hzero,map_zero]
  have hnormal (x : A) (y : B) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : C x y = 0) :
      z ∉ LinearMap.range (productBilinearDifferential C x y) := by
    intro h
    obtain ⟨i,t,he⟩ := hcover x y hx hy hxy z h
    exact hEscape i t he
  let L := Submodule.span ℂ {z}
  let T := L.mkQ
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
  let f := Module.finBasis ℂ (E ⧸ L)
  obtain ⟨G,hG,hOpen⟩ := prescribed_source_surjectivity_is_open_condition (T.comp D)
    (Module.finrank ℂ B + 1) hD f
  obtain ⟨M,hM,hDis⟩ := prescribed_preprojection_preserves_all_clean_normal_images
    C Cp g hA htwo T hT G hG
  let Q := ((Matrix.of (fun i j => M (i,j))).mulVecLin.comp f.equivFun.toLinearMap).comp T
  have hQz : Q z = 0 := by
    have ht : T z = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self z)
    simp [Q,ht]
  exact ⟨Q,u,hz,hQz,hOpen M hM,hDis⟩

#print axioms high_derivative_forces_actual_extra_regular_zero
end PPTRank
