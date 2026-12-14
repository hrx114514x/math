import Suite.PrattResumeBinarySpineTail
import Suite.PrattResumeBinaryModelFixedLaw
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
namespace Pratt
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem pratt_iid_coordinate_map {A : Type*} [MeasurableSpace A] (ν : Measure A)
    [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ=>ν)).map (fun w : ℕ→A=>w n)=ν := by
  classical
  ext E hE
  rw [Measure.map_apply (measurable_pi_apply n) hE]
  have e : (fun w : ℕ→A=>w n) ⁻¹' E=Set.pi (↑({n}:Finset ℕ) : Set ℕ) (fun _=>E) := by
    ext w
    simp [Set.mem_pi]
  rw [e,Measure.infinitePi_pi (fun _ : ℕ=>ν) (s:={n}) (t:=fun _=>E) (fun _ _=>hE),
    Finset.prod_singleton]

def prattGEMMarkedProduct (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measure ((ℕ→ℝ)×(ℕ→ℝ)) :=
  prattWalkUniformProduct.prod (Measure.infinitePi (fun _ : ℕ=>ν))

def prattGEMSpineMarks (z : PrattTree→ℝ) (ω : PrattTree) : (ℕ→ℝ)×(ℕ→ℝ) :=
  ((binarySpineSplit ω).1,fun n=>z (binaryCurry (binarySpineSplit ω).2 n))

theorem prattGEMSpineMarks_preserving (z : PrattTree→ℝ) (hz : Measurable z) :
    MeasurePreserving (prattGEMSpineMarks z) prattTreeLaw
      (letI : IsProbabilityMeasure (prattTreeLaw.map z) := isProbabilityMeasure_map hz.aemeasurable
       prattGEMMarkedProduct (prattTreeLaw.map z)) := by
  have m := binarySpineSplit_preserving.measurable
  refine ⟨(measurable_fst.comp m).prodMk
    (measurable_pi_lambda _ fun n => hz.comp
      ((measurable_pi_apply n).comp (binaryCurry_measurable.comp (measurable_snd.comp m)))),?_⟩
  unfold prattGEMSpineMarks prattGEMMarkedProduct
  rw [binarySpineMarks_map _ hz]
  unfold prattIIDMapped
  congr 1
  unfold binaryIID prattWalkUniformProduct
  simp only [pratt_binary_uniform_eq_original_uniform]

theorem pratt_gem_mark_product_preserving (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun x : (ℕ→ℝ)×(ℕ→ℝ)=>(x.1,x.2 n)) (prattGEMMarkedProduct ν)
      (prattWalkUniformProduct.prod ν) := by
  refine ⟨measurable_id.prodMap (measurable_pi_apply n),?_⟩
  change (prattGEMMarkedProduct ν).map (Prod.map id (fun w : ℕ→ℝ=>w n))=_
  unfold prattGEMMarkedProduct
  rw [←Measure.map_prod_map _ _ measurable_id (measurable_pi_apply n),Measure.map_id,pratt_iid_coordinate_map]

theorem pratt_gem_weighted_marks_abs_summable (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) :
    ∀ᵐ x ∂prattGEMMarkedProduct ν, Summable (fun n=>‖prattLabelStickWeight x.1 n*x.2 n‖) := by
  let F (n : ℕ) (x : (ℕ→ℝ)×(ℕ→ℝ)) := prattLabelStickWeight x.1 n*x.2 n
  have iX (n : ℕ) : Integrable (fun U=>prattLabelStickWeight U n) prattWalkUniformProduct := by
    simpa only [pow_one] using pratt_label_stick_weight_power_integrable n 1
  have h (n : ℕ) : Integrable (F n) (prattGEMMarkedProduct ν) :=
    pratt_integrable_preserving_comp (pratt_gem_mark_product_preserving ν n) ((iX n).mul_prod hν)
  have hE (n : ℕ) : (∫ x,‖F n x‖ ∂prattGEMMarkedProduct ν)=
      (1/2:ℝ)^(n+1)*(∫ t : ℝ,‖t‖ ∂ν) := by
    have I := (iX n).mul_prod hν
    calc
      _ = (∫ x : (ℕ→ℝ)×ℝ,‖prattLabelStickWeight x.1 n*x.2‖ ∂prattWalkUniformProduct.prod ν) :=
        pratt_integral_preserving_comp (pratt_gem_mark_product_preserving ν n) I.norm.aestronglyMeasurable
      _ = _ := by
        simp_rw [norm_mul]
        rw [integral_prod_mul (fun U=>‖prattLabelStickWeight U n‖) (fun t : ℝ=>‖t‖)]
        congr 1
        have hn := (pratt_label_stick_moments n 1).2
        norm_num at hn
        refine (integral_congr_ae ?_).trans hn
        filter_upwards [pratt_label_stick_weight_bounds n] with U hu
        exact Real.norm_of_nonneg hu.1
  have hs : Summable (fun n=>∫ x,‖F n x‖ ∂prattGEMMarkedProduct ν) := by
    rw [show (fun n=>∫ x,‖F n x‖ ∂prattGEMMarkedProduct ν) =
       fun n=>(1/2:ℝ)^n*(1/2)*(∫ t : ℝ,‖t‖ ∂ν) from funext (fun n=>(hE n).trans (by rw [pow_succ]))]
    exact ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_right _).mul_right _
  exact (pratt_label_absolute_error_converges (prattGEMMarkedProduct ν) F h hs).1.mono fun _ h=>h.1

theorem pratt_gem_spine_toll_abs_summable :
    ∀ᵐ U ∂prattWalkUniformProduct,
      Summable (fun n=>‖prattLabelStickResidual U n*prattBinaryToll (U n)‖) ∧
      Tendsto (prattLabelStickResidual U) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    pratt_binary_toll_continuous.continuousOn
  have hE (n : ℕ) : (∫ U,‖prattLabelStickResidual U n‖ ∂prattWalkUniformProduct)=(1/2:ℝ)^n := by
    have H := (pratt_label_stick_moments n 1).1
    norm_num at H
    refine (integral_congr_ae ?_).trans H
    filter_upwards [pratt_label_stick_residual_bounds n] with U hU
    exact Real.norm_of_nonneg hU.1
  have hs : Summable (fun n=>∫ U,‖prattLabelStickResidual U n‖ ∂prattWalkUniformProduct) := by
    simp only [hE]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have H := (pratt_label_absolute_error_converges prattWalkUniformProduct
    (fun n U=>prattLabelStickResidual U n) pratt_label_stick_residual_integrable hs).1
  filter_upwards [H,pratt_walk_uniform_ae] with U hU hU'
  refine ⟨Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_ (hU.1.mul_right C),
    tendsto_zero_iff_norm_tendsto_zero.mpr hU.1.tendsto_atTop_zero⟩
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC (U n) ⟨(hU' n).1.le,(hU' n).2.le⟩) (norm_nonneg _)

theorem pratt_measurable_real_tsum {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ→Ω→ℝ) (hf : ∀ n,Measurable (f n)) :
    Measurable (fun x=>∑' n,f n x) := by
  classical
  let A (N : ℕ) (x : Ω) := ∑ n∈Finset.range N,|f n x|
  let P (N : ℕ) (x : Ω) := ∑ n∈Finset.range N,f n x
  have aM (N : ℕ) : StronglyMeasurable (A N) :=
    ((Finset.range N).measurable_sum fun n _=>continuous_abs.measurable.comp (hf n)).stronglyMeasurable
  have pM (N : ℕ) : StronglyMeasurable (P N) :=
    ((Finset.range N).measurable_sum fun n _=>hf n).stronglyMeasurable
  let S : Set Ω := {x | Summable (fun n=>f n x)}
  have sM : MeasurableSet S := by
    have h := StronglyMeasurable.measurableSet_exists_tendsto (l:=(atTop : Filter ℕ)) aM
    convert h using 1
    ext x
    constructor
    · intro hx
      exact ⟨_,(Summable.abs hx).hasSum.tendsto_sum_nat⟩
    · rintro ⟨u,hu⟩
      apply Summable.of_abs
      refine summable_of_sum_range_le (fun n=>abs_nonneg _) (fun j=>ge_of_tendsto hu ?_)
      exact Filter.eventually_atTop.mpr ⟨j,fun k hj=>Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hj) (fun n _ _=>abs_nonneg _)⟩
  have eq : (fun x=>∑' n,f n x) = S.piecewise (fun x=>limUnder atTop (fun N=>P N x)) (fun _=>0) := by
    funext x
    by_cases h : x∈S
    · rw [Set.piecewise_eq_of_mem S _ _ h]
      exact h.hasSum.tendsto_sum_nat.limUnder_eq.symm
    · rw [Set.piecewise_eq_of_not_mem S _ _ h]
      exact tsum_eq_zero_of_not_summable h
  rw [eq]
  exact (StronglyMeasurable.limUnder (l:=(atTop : Filter ℕ)) pM).measurable.piecewise sM measurable_const

def prattGEMValue (x : (ℕ→ℝ)×(ℕ→ℝ)) : ℝ :=
  1+(∑' n,binaryTollLog (prattLabelStickWeight x.1 n))+
    (∑' n,prattLabelStickWeight x.1 n*x.2 n)

theorem prattGEMValue_measurable : Measurable prattGEMValue := by
  have E (n : ℕ) : Measurable (fun x : (ℕ→ℝ)×(ℕ→ℝ)=>
      binaryTollLog (prattLabelStickWeight x.1 n)) :=
    binaryTollLog_continuous.measurable.comp
      ((pratt_label_stick_weight_measurable n).comp measurable_fst)
  have W (n : ℕ) : Measurable (fun x : (ℕ→ℝ)×(ℕ→ℝ)=>prattLabelStickWeight x.1 n*x.2 n) :=
    ((pratt_label_stick_weight_measurable n).comp measurable_fst).mul
      ((measurable_pi_apply n).comp measurable_snd)
  exact (measurable_const.add (pratt_measurable_real_tsum _ E)).add (pratt_measurable_real_tsum _ W)

theorem pratt_gem_actual_model_exists :
    ∃ (ν : Measure ℝ) (hν : IsProbabilityMeasure ν), PrattCenteredLaw ν ∧
      (@prattGEMMarkedProduct ν hν).map prattGEMValue=ν ∧
      (∫ x : ℝ,x^2 ∂ν)=2-Real.pi^2/6 := by
  obtain ⟨Z,hZ⟩ := pratt_tree_centered_fixed_point
  let z : PrattTree→ℝ := Z.1
  let ν := prattTreeLaw.map z
  have hz : Measurable z := (Lp.stronglyMeasurable Z.1).measurable
  have aez : z=ᵐ[prattTreeLaw] prattTreeStepFun z := by
    have h := prattTreeStep_coe Z
    rw [hZ] at h
    exact h
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_map hz.aemeasurable
  letI := hν
  have cν : PrattCenteredLaw ν := by
    exact ⟨(integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable hz.aemeasurable).2
      ((Lp.memLp Z.1).integrable (by norm_num)),
      (integrable_map_measure (continuous_id.pow 2).stronglyMeasurable.aestronglyMeasurable hz.aemeasurable).2
        (Lp.memLp Z.1).integrable_sq,
      (integral_map hz.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).trans Z.2⟩
  have fν : prattBinaryLawStep ν=ν := by
    rw [←pratt_law_pushforward prattTreeLaw z hz]
    have h := Measure.map_map (prattModelT_measurable hz) binaryTreeSplit_measurable
      (μ:=prattTreeLaw)
    rw [binaryTreeSplit_preserving.map_eq] at h
    exact h.trans (Measure.map_congr aez.symm)
  have hm := prattGEMSpineMarks_preserving z hz
  have aeu := binarySpineUniform_preserving.quasiMeasurePreserving.ae pratt_walk_uniform_ae
  have aet := binarySpineUniform_preserving.quasiMeasurePreserving.ae pratt_gem_spine_toll_abs_summable
  have aem := hm.quasiMeasurePreserving.ae (pratt_gem_weighted_marks_abs_summable ν cν.1)
  have aer := pratt_tree_spine_recurrence z aez
  have aeTail := pratt_gem_tree_tail_ae_zero z hz (Lp.memLp Z.1).integrable_sq
  have he : prattGEMValue ∘ prattGEMSpineMarks z =ᵐ[prattTreeLaw] z := by
    filter_upwards [aeu,aet,aem,aer,aeTail] with ω hu ht hm' hr hl
    have h := pratt_gem_binary_children_infinite (binarySpineSplit ω).1
      (fun n=>z (binaryCurry (binarySpineSplit ω).2 n)) (fun n=>z (binaryRightAt n ω))
      hu hr ht.2 hl ht.1.of_norm hm'.of_norm
    change prattGEMValue (prattGEMSpineMarks z ω)=z ω
    unfold prattGEMValue prattGEMSpineMarks
    exact h.2.symm
  refine ⟨ν,hν,cν,?_,pratt_binary_fixed_law_variance ν cν fν⟩
  rw [←hm.map_eq,Measure.map_map prattGEMValue_measurable hm.measurable]
  exact Measure.map_congr he

#print axioms pratt_gem_actual_model_exists
end
end Pratt
