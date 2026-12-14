import Suite.PrattResumeLabelDepthSamplingSoftLimit
import Suite.PrattResumeLabelDepthMarkedWindowWeak
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BoundedContinuousFunction BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def prattLabelSampleSoftGate (δ : ℝ) (k : ℕ) (x : Fin k→PrattMarkSpace) : ℝ :=
  (∏ i,prattLabelSoftRamp δ δ (x i).1.val) *
    prattLabelSoftRamp δ δ (1-∑ i,(x i).1.val)

theorem pratt_label_sample_soft_gate_range (δ : ℝ) (k : ℕ) (x : Fin k→PrattMarkSpace) :
    0≤prattLabelSampleSoftGate δ k x ∧ prattLabelSampleSoftGate δ k x≤1 := by
  unfold prattLabelSampleSoftGate
  have hL : 0≤∏ i,prattLabelSoftRamp δ δ (x i).1.val :=
    Finset.prod_nonneg (fun i _=>(pratt_label_soft_ramp_range _ _ _).1)
  have hU : (∏ i,prattLabelSoftRamp δ δ (x i).1.val)≤1 :=
    Finset.prod_le_one (fun i _=>(pratt_label_soft_ramp_range _ _ _).1)
      (fun i _=>(pratt_label_soft_ramp_range _ _ _).2)
  obtain ⟨hR,hR'⟩:=pratt_label_soft_ramp_range δ δ (1-∑ i,(x i).1.val)
  exact ⟨mul_nonneg hL hR,mul_le_one₀ hU hR hR'⟩

theorem pratt_label_sample_soft_gate_zero (δ : ℝ) (hδ : 0<δ) (k : ℕ)
    (x : Fin k→PrattMarkSpace) (h : ¬prattLabelMarkedInterior k δ x) :
    prattLabelSampleSoftGate δ k x=0 := by
  unfold prattLabelMarkedInterior at h
  unfold prattLabelSampleSoftGate
  by_cases H : ∀ i,δ≤(x i).1.val
  · have hr : 1-δ<∑ i,(x i).1.val := lt_of_not_ge (fun h'=>h ⟨H,h'⟩)
    rw [pratt_label_soft_ramp_zero δ δ _ hδ (by linarith only [hr]),mul_zero]
  · push_neg at H
    obtain ⟨i,hi⟩:=H
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (pratt_label_soft_ramp_zero δ δ _ hδ hi.le),zero_mul]

theorem pratt_label_sample_soft_gate_continuous (δ : ℝ) (k : ℕ) :
    Continuous (prattLabelSampleSoftGate δ k) := by
  have ramp : Continuous (prattLabelSoftRamp δ δ) :=
    continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))
  unfold prattLabelSampleSoftGate
  exact (continuous_finset_prod _ (fun i _=>ramp.comp (continuous_subtype_val.comp
    (continuous_fst.comp (continuous_apply i))))).mul
      (ramp.comp (continuous_const.sub (continuous_finset_sum _ (fun i _=>
        continuous_subtype_val.comp (continuous_fst.comp (continuous_apply i))))))

def prattLabelObservedMarkValue (k : ℕ) (x : Fin k→PrattMarkSpace) : ℝ :=
  1+∑ i,((x i).1.val*(Real.log ((x i).1.val)+(x i).2))

theorem pratt_label_observed_mark_continuous (k : ℕ) :
    Continuous (prattLabelObservedMarkValue k) := by
  unfold prattLabelObservedMarkValue
  apply continuous_const.add
  apply continuous_finset_sum
  intro i _
  let v (x : Fin k→PrattMarkSpace) := (x i).1.val
  have hv : Continuous v := continuous_subtype_val.comp (continuous_fst.comp (continuous_apply i))
  have hz : Continuous (fun x : Fin k→PrattMarkSpace=>(x i).2) := continuous_snd.comp (continuous_apply i)
  have hE : Continuous (fun x=>v x*Real.log (v x)) := Real.continuous_mul_log.comp hv
  convert hE.add (hv.mul hz) using 1
  ext x
  unfold v
  ring

def prattLabelSoftOfBoundedTest (δ : ℝ) (k : ℕ) (F : ℝ→ᵇℝ) :
    (Fin k→PrattMarkSpace)→ᵇℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x=>prattLabelSampleSoftGate δ k x*F (prattLabelObservedMarkValue k x),
      (pratt_label_sample_soft_gate_continuous δ k).mul
        (F.continuous.comp (pratt_label_observed_mark_continuous k))⟩
    (2*‖F‖) (fun x y=>by
      rw [Real.dist_eq]
      change |prattLabelSampleSoftGate δ k x*F (prattLabelObservedMarkValue k x)-
        prattLabelSampleSoftGate δ k y*F (prattLabelObservedMarkValue k y)|≤_
      have h (z : Fin k→PrattMarkSpace) :
          |prattLabelSampleSoftGate δ k z*F (prattLabelObservedMarkValue k z)|≤‖F‖ := by
        obtain ⟨h0,h1⟩:=pratt_label_sample_soft_gate_range δ k z
        rw [abs_mul,abs_of_nonneg h0,mul_comm]
        exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (BoundedContinuousFunction.norm_coe_le_norm F _)
      exact (abs_sub _ _).trans ((add_le_add (h x) (h y)).trans_eq (by ring)))

theorem pratt_label_soft_of_bounded_test_support (δ : ℝ) (hδ : 0<δ) (k : ℕ) (F : ℝ→ᵇℝ) :
    ∀ x,¬prattLabelMarkedInterior k δ x→prattLabelSoftOfBoundedTest δ k F x=0 := by
  intro x h
  change prattLabelSampleSoftGate δ k x*F (prattLabelObservedMarkValue k x)=0
  rw [pratt_label_sample_soft_gate_zero δ hδ k x h,zero_mul]


def prattLabelSampleSoftGateBCF (δ : ℝ) (k : ℕ) : (Fin k → PrattMarkSpace) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨prattLabelSampleSoftGate δ k, pratt_label_sample_soft_gate_continuous δ k⟩ 1
    (fun x y => by
      rw [Real.dist_eq]
      change |prattLabelSampleSoftGate δ k x-prattLabelSampleSoftGate δ k y| ≤ 1
      exact abs_le.mpr ⟨by linarith only [(pratt_label_sample_soft_gate_range δ k x).1,
        (pratt_label_sample_soft_gate_range δ k y).2],
        by linarith only [(pratt_label_sample_soft_gate_range δ k x).2,
          (pratt_label_sample_soft_gate_range δ k y).1]⟩)

theorem pratt_label_soft_gate_BCF_test_support (δ : ℝ) (hδ : 0 < δ) (k : ℕ)
    (G : (Fin k → PrattMarkSpace) →ᵇ ℝ) :
    ∀ x, ¬prattLabelMarkedInterior k δ x → (prattLabelSampleSoftGateBCF δ k * G) x = 0 := by
  intro x hx
  rw [BoundedContinuousFunction.mul_apply]
  change prattLabelSampleSoftGate δ k x * G x = 0
  rw [pratt_label_sample_soft_gate_zero δ hδ k x hx, zero_mul]

def prattLabelSampleResidualBCF (k : ℕ) : (Fin k → PrattMarkSpace) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => 1 - ∑ i,(x i).1.val,
    continuous_const.sub (continuous_finset_sum _ (fun i _ =>
      continuous_subtype_val.comp (continuous_fst.comp (continuous_apply i))))⟩ (2*(1+k))
    (fun x y => by
      rw [Real.dist_eq]
      have hh (z : Fin k → PrattMarkSpace) : |1-∑ i,(z i).1.val|≤1+k := by
        have h₁ : 0≤∑ i,(z i).1.val := Finset.sum_nonneg (fun i _ => (z i).1.property.1)
        have h₂ : (∑ i,(z i).1.val)≤k := (Finset.sum_le_sum (fun i _ => (z i).1.property.2)).trans_eq (by simp)
        exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁,show (0:ℝ)≤k by positivity]⟩
      exact (abs_sub _ _).trans ((add_le_add (hh x) (hh y)).trans_eq (by ring)))

theorem pratt_label_soft_gate_eventually_one (k : ℕ) (x : Fin k → PrattMarkSpace)
    (h : (∀ i, 0 < (x i).1.val) ∧ (∑ i,(x i).1.val)<1)
    (δ : ℕ → ℝ) (hδ : ∀ n,0<δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, prattLabelSampleSoftGate (δ n) k x=1 := by
  have hh (a : ℝ) (ha : 0<a) : ∀ᶠ n in atTop, δ n + δ n ≤ a := by
    have h' : Tendsto (fun n=>δ n+δ n) atTop (𝓝 0) := by simpa using hδ0.add hδ0
    exact (h'.eventually (Iio_mem_nhds ha)).mono (fun n hn => le_of_lt hn)
  have hc : ∀ᶠ n in atTop, ∀ i : Fin k, δ n + δ n ≤ (x i).1.val :=
    eventually_all.mpr (fun i => hh _ (h.1 i))
  filter_upwards [hc,hh _ (sub_pos.mpr h.2)] with n hn hm
  unfold prattLabelSampleSoftGate
  rw [pratt_label_soft_ramp_one _ _ _ (hδ n) hm]
  have hEval (i : Fin k) : prattLabelSoftRamp (δ n) (δ n) (x i).1.val=1 :=
    pratt_label_soft_ramp_one _ _ _ (hδ n) (hn i)
  simp [hEval]

#print axioms pratt_label_soft_of_bounded_test_support
#print axioms pratt_label_soft_gate_eventually_one
end
end Pratt
