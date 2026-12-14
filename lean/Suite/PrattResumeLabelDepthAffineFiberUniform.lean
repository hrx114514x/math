import Suite.PrattResumeLabelDepthDisintegratedTestBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace Pratt
open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_affine_test_integral_continuous (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (F : PrattBoundedSmoothTest) :
    Continuous (fun z : ℝ×ℝ=>∫ y,F.f (z.1+z.2*y) ∂ρ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨C,hC⟩:=F.bound
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ=>C)
  · exact Eventually.of_forall (fun b=>
      (F.cont.comp (continuous_const.add (continuous_const.mul continuous_id))).measurable.aestronglyMeasurable)
  · refine Eventually.of_forall (fun b=>Eventually.of_forall (fun y=>?_))
    simpa only [Real.norm_eq_abs] using hC (b.1+b.2*y)
  · exact integrable_const _
  · exact Eventually.of_forall (fun y=>
      (F.cont.comp (continuous_fst.add (continuous_snd.mul continuous_const))).continuousAt)

theorem pratt_label_affine_fiber_uniform (ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ))
    (hCDF : ∀ t : ℝ,0≤t→t≤1→(ν : Measure (Icc (0:ℝ) 1×ℝ))
      {z | z.1.val≤t}=ENNReal.ofReal t)
    (μ : ProbabilityMeasure ℝ) (D : ℝ) (F : PrattBoundedSmoothTest)
    (hI : ∀ G : PrattBoundedSmoothTest,∀ s t : ℝ,0<s→s<t→t<1→
      |(∫ z in (Ioc s t×ˢ univ),G.f z.2 ∂prattLabelMarkedRealExtension ν)-
        (t-s)*(∫ z,G.f z ∂(μ:Measure ℝ))|≤D*(t-s)) :
    ∀ᵐ v ∂prattUnitUniform,∀ s w : ℝ,0≤w→
      |(∫ y,F.f (s+w*y) ∂prattLabelMarkedConditional ν v)-
        (∫ y,F.f (s+w*y) ∂(μ:Measure ℝ))|≤w^2*D := by
  let ρ := prattLabelMarkedConditional ν
  letI : IsMarkovKernel ρ := (pratt_label_marked_disintegration ν hCDF).1
  have hRat (p : ℚ×ℚ) : ∀ᵐ v ∂prattUnitUniform,(0:ℚ)<p.2 →
      |(∫ y,F.f ((p.1:ℝ)+(p.2:ℝ)*y) ∂ρ v)-
        (∫ y,F.f ((p.1:ℝ)+(p.2:ℝ)*y) ∂(μ:Measure ℝ))|≤(p.2:ℝ)^2*D := by
    by_cases hp : (0:ℚ)<p.2
    · have hP : (0:ℝ)<p.2 := by exact_mod_cast hp
      let G := F.affine (p.1:ℝ) (p.2:ℝ) hP
      filter_upwards [pratt_label_disintegrated_single_test_bound ν hCDF μ D G (hI G)] with v hv _
      change |(∫ y,F.f ((p.1:ℝ)+(p.2:ℝ)*y)/((p.2:ℝ)*(p.2:ℝ)) ∂ρ v)-
        (∫ y,F.f ((p.1:ℝ)+(p.2:ℝ)*y)/((p.2:ℝ)*(p.2:ℝ)) ∂(μ:Measure ℝ))|≤D at hv
      simp only [integral_div,←sub_div,abs_div,abs_of_pos (mul_pos hP hP)] at hv
      exact ((div_le_iff₀ (mul_pos hP hP)).mp hv).trans_eq (by ring)
    · exact Eventually.of_forall (fun _ h=>False.elim (hp h))
  have hR := ae_all_iff.mpr hRat
  filter_upwards [hR] with v hv s w hw
  by_cases h : w=0
  · simp [h]
  let S : Set (ℝ×ℝ) := {z |
    |(∫ y,F.f (z.1+z.2*y) ∂ρ v)-(∫ y,F.f (z.1+z.2*y) ∂(μ:Measure ℝ))|≤z.2^2*D}
  have hS : IsClosed S := isClosed_le
    ((pratt_label_affine_test_integral_continuous (ρ v) F).sub
      (pratt_label_affine_test_integral_continuous (μ:Measure ℝ) F)).abs
    ((continuous_snd.pow 2).mul continuous_const)
  have hA : (s,w)∈closure ((fun p : ℚ×ℚ=>((p.1:ℝ),(p.2:ℝ))) '' {p | (0:ℚ)<p.2}) := by
    have hw' := lt_of_le_of_ne hw (Ne.symm h)
    apply Metric.mem_closure_iff.mpr
    intro e he
    obtain ⟨a,ha1,ha2⟩:=exists_rat_btwn (show s-e/2<s+e/2 by linarith)
    obtain ⟨b,hb1,hb2⟩:=exists_rat_btwn (show max 0 (w-e/2)<w+e/2 by
      exact max_lt (by linarith) (by linarith))
    have hb : (0:ℚ)<b := by
      exact_mod_cast (le_max_left (0:ℝ) (w-e/2)).trans_lt hb1
    refine ⟨((a:ℝ),(b:ℝ)),⟨(a,b),hb,rfl⟩,?_⟩
    rw [Prod.dist_eq, max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,
      abs_lt.mpr ⟨by linarith,by linarith [(le_max_right (0:ℝ) (w-e/2)).trans_lt hb1]⟩⟩
  exact (closure_minimal (by rintro _ ⟨p,hp,rfl⟩; exact hv p hp) hS) hA

#print axioms pratt_label_affine_fiber_uniform
end
end Pratt
