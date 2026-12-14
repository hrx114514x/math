import Suite.PrattResumeLabelDepthFirstMarginalLimit
import Suite.PrattResumeLabelDepthSmoothLawDistance
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BoundedContinuousFunction ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2100000

def prattLabelSoftRamp (a r x : ℝ) : ℝ :=
  max 0 (min 1 ((x-a)/r))

theorem pratt_label_soft_ramp_range (a r x : ℝ) :
    0≤prattLabelSoftRamp a r x ∧ prattLabelSoftRamp a r x≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem pratt_label_soft_ramp_zero (a r x : ℝ) (hr : 0<r) (h : x≤a) :
    prattLabelSoftRamp a r x=0 := by
  unfold prattLabelSoftRamp
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hr.le)

theorem pratt_label_soft_ramp_one (a r x : ℝ) (hr : 0<r) (h : a+r≤x) :
    prattLabelSoftRamp a r x=1 := by
  unfold prattLabelSoftRamp
  rw [min_eq_left ((le_div_iff₀ hr).mpr (by linarith)),max_eq_right zero_le_one]

def prattLabelSoftWindow (s t r x : ℝ) : ℝ :=
  prattLabelSoftRamp s r x * (1-prattLabelSoftRamp t r x)

theorem pratt_label_soft_window_range (s t r x : ℝ) :
    0≤prattLabelSoftWindow s t r x ∧ prattLabelSoftWindow s t r x≤1 := by
  unfold prattLabelSoftWindow
  obtain ⟨h1,h2⟩:=pratt_label_soft_ramp_range s r x
  obtain ⟨h3,h4⟩:=pratt_label_soft_ramp_range t r x
  exact ⟨mul_nonneg h1 (sub_nonneg.mpr h4),
    mul_le_one₀ h2 (sub_nonneg.mpr h4) (sub_le_self _ h3)⟩

theorem pratt_label_soft_window_continuous (s t r : ℝ) :
    Continuous (prattLabelSoftWindow s t r) := by
  unfold prattLabelSoftWindow prattLabelSoftRamp
  exact (continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))).mul
    (continuous_const.sub (continuous_const.max (continuous_const.min
      ((continuous_id.sub continuous_const).div_const _))))

theorem pratt_label_soft_window_indicator_agrees (s t r x : ℝ) (hr : 0<r)
    (h : x∉Ioc s (s+r) ∪ Ioc t (t+r)) :
    prattLabelSoftWindow s t r x=(Ioc s t).indicator (fun _ : ℝ=>(1:ℝ)) x := by
  have hS : x≤s ∨ s+r≤x := by
    by_contra! hh
    exact h (Or.inl ⟨hh.1,hh.2.le⟩)
  have hT : x≤t ∨ t+r≤x := by
    by_contra! hh
    exact h (Or.inr ⟨hh.1,hh.2.le⟩)
  rcases hS with hS|hS <;> rcases hT with hT|hT
  · simp [prattLabelSoftWindow,pratt_label_soft_ramp_zero s r x hr hS,not_lt_of_ge hS]
  · simp [prattLabelSoftWindow,pratt_label_soft_ramp_zero s r x hr hS,not_lt_of_ge hS]
  · have hsx : s<x := by linarith
    simp [prattLabelSoftWindow,pratt_label_soft_ramp_one s r x hr hS,
      pratt_label_soft_ramp_zero t r x hr hT,hsx,hT]
  · have htx : t<x := by linarith
    simp [prattLabelSoftWindow,pratt_label_soft_ramp_one t r x hr hT,not_le_of_gt htx]

theorem pratt_label_marked_soft_window_error (ν : ProbabilityMeasure (Icc (0:ℝ) 1×ℝ))
    (F : PrattBoundedSmoothTest) (C : ℝ) (hC : 0≤C) (hF : ∀ x,|F.f x|≤C)
    (s t r : ℝ) (hr : 0<r) :
    |(∫ z in {z : Icc (0:ℝ) 1×ℝ | (z.1:ℝ)∈Ioc s t},F.f z.2 ∂(ν:Measure _))-
      (∫ z : Icc (0:ℝ) 1×ℝ,F.f z.2 * prattLabelSoftWindow s t r (z.1:ℝ) ∂(ν:Measure (Icc (0:ℝ) 1×ℝ)))|≤
      C *((ν:Measure _).real {z : Icc (0:ℝ) 1×ℝ | (z.1:ℝ)∈Ioc s (s+r) ∪ Ioc t (t+r)}) := by
  let X := Icc (0:ℝ) 1×ℝ
  let A : Set X := {z | (z.1:ℝ)∈Ioc s t}
  let E : Set X := {z | (z.1:ℝ)∈Ioc s (s+r) ∪ Ioc t (t+r)}
  let f (z : X) := F.f z.2
  let G (z : X) := prattLabelSoftWindow s t r (z.1:ℝ)
  have hf : Continuous f := F.cont.comp continuous_snd
  have hG : Continuous G := (pratt_label_soft_window_continuous s t r).comp
    (continuous_subtype_val.comp continuous_fst)
  have hA : MeasurableSet A := (measurable_subtype_coe.comp measurable_fst) measurableSet_Ioc
  have hE : MeasurableSet E :=
    (measurable_subtype_coe.comp measurable_fst) (measurableSet_Ioc.union measurableSet_Ioc)
  have hi : Integrable f (ν:Measure X) :=
    (integrable_const C).mono' hf.measurable.aestronglyMeasurable
      (Eventually.of_forall (fun z=>by simpa only [f,Real.norm_eq_abs] using hF z.2))
  have hi' : Integrable (fun z=>f z*G z) (ν:Measure X) := by
    apply (integrable_const C).mono' (hf.mul hG).measurable.aestronglyMeasurable
    filter_upwards with z
    obtain ⟨h0,h1⟩:=pratt_label_soft_window_range s t r z.1.val
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h0]
    exact mul_le_of_le_one_right (abs_nonneg _) h1 |>.trans (hF z.2)
  change |(∫ z in A,f z ∂(ν:Measure X))-(∫ z,f z*G z ∂(ν:Measure X))|≤C*(ν:Measure X).real E
  rw [←integral_indicator hA,←integral_sub (hi.indicator hA) hi',←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  suffices H : ∀ z : X,‖A.indicator f z-f z*G z‖≤E.indicator (fun _=>C) z by
    exact (integral_mono ((hi.indicator hA).sub hi').norm ((integrable_const C).indicator hE) H).trans_eq
      (by rw [integral_indicator_const _ hE,smul_eq_mul,mul_comm])
  intro z
  by_cases h : z∈E
  · rw [indicator_of_mem h,Real.norm_eq_abs]
    obtain ⟨hg0,hg1⟩:=pratt_label_soft_window_range s t r z.1.val
    by_cases hA' : z∈A
    · rw [indicator_of_mem hA',show f z-f z*G z=f z*(1-G z) by ring,
        abs_mul,abs_of_nonneg (sub_nonneg.mpr hg1)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hg0)).trans (hF z.2)
    · rw [indicator_of_not_mem hA',zero_sub,abs_neg,abs_mul,abs_of_nonneg hg0]
      exact (mul_le_of_le_one_right (abs_nonneg _) hg1).trans (hF z.2)
  · rw [indicator_of_not_mem h]
    have gg := pratt_label_soft_window_indicator_agrees s t r z.1.val hr h
    change G z=(Ioc s t).indicator (fun _ : ℝ=>(1:ℝ)) z.1.val at gg
    by_cases hA' : z∈A
    · simp [indicator_of_mem hA',gg,indicator_of_mem (show z.1.val∈Ioc s t from hA')]
    · simp [indicator_of_not_mem hA',gg,indicator_of_not_mem (show z.1.val∉Ioc s t from hA')]

#print axioms pratt_label_marked_soft_window_error
end
end Pratt
