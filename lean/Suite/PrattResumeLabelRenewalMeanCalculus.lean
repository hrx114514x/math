import Suite.PrattResumeLabelRenewalRemainder
import Suite.PrattResumeLabelRenewalPrimitiveLimit

namespace Pratt
open MeasureTheory Set Filter
open scoped Interval Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2800000

theorem pratt_label_profile_measurable (f : ℕ→ℝ) :
    Measurable (prattLabelRenewalProfile f) := by
  have HM : Measurable (fun t : ℝ=>⌊Real.exp t⌋₊) := by
    refine measurable_to_countable' (fun (n : ℕ)=>?_)
    have H : (fun t : ℝ=>⌊Real.exp t⌋₊) ⁻¹' ({n}:Set ℕ) = Real.exp ⁻¹' Ico (n:ℝ) ((n:ℝ)+1) := by
      ext t
      exact Nat.floor_eq_iff (Real.exp_pos _).le
    rw [H]
    exact Real.continuous_exp.measurable measurableSet_Ico
  exact (Real.continuous_exp.comp continuous_neg).measurable.mul
    ((measurable_of_countable (fun N : ℕ=>∑ p∈(Finset.Icc 1 N).filter Nat.Prime,f p)).comp HM)

def prattLabelLogJumps : Set ℝ := Set.range (fun n : ℕ=>Real.log (n:ℝ))

theorem pratt_label_log_jumps_countable : prattLabelLogJumps.Countable := Set.countable_range _

theorem pratt_label_profile_continuousAt (f : ℕ→ℝ) (u : ℝ) (hu : 0<u)
    (hU : u∉prattLabelLogJumps) : ContinuousAt (prattLabelRenewalProfile f) u := by
  let n := ⌊Real.exp u⌋₊
  have hL : (n:ℝ)<Real.exp u := by
    apply lt_of_le_of_ne (Nat.floor_le (Real.exp_pos _).le)
    intro H
    exact hU ⟨n,by change Real.log (n:ℝ)=u; rw [H,Real.log_exp]⟩
  have hR : Real.exp u<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have HL := Real.continuous_exp.continuousAt.eventually (eventually_gt_nhds hL)
  have HR := Real.continuous_exp.continuousAt.eventually (eventually_lt_nhds hR)
  let z := ∑ p∈(Finset.Icc 1 n).filter Nat.Prime,f p
  have HC : ContinuousAt (fun v : ℝ=>Real.exp (-v)*z) u :=
    ((Real.continuous_exp.comp continuous_neg).mul continuous_const).continuousAt
  refine HC.congr ?_
  filter_upwards [HL,HR] with v hL hR
  have H : ⌊Real.exp v⌋₊=n := (Nat.floor_eq_iff (Real.exp_pos _).le).mpr ⟨hL.le,hR⟩
  simp [prattLabelRenewalProfile,prattLabelExpPrimeSum,H,z]

theorem pratt_label_profile_bound_all (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1)
    (u : ℝ) : |prattLabelRenewalProfile (labelCost g) u|≤8 := by
  by_cases h : 0≤u
  · exact pratt_label_renewal_profile_bound g hg u h
  · have hE : Real.exp u≤1 := Real.exp_le_one_iff.mpr (le_of_not_ge h)
    have hN : ⌊Real.exp u⌋₊≤1 := by
      have H := Nat.floor_mono hE
      simpa only [Nat.floor_one] using H
    have H : (Finset.Icc 1 ⌊Real.exp u⌋₊).filter Nat.Prime=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨hP,hPr⟩ := Finset.mem_filter.mp hp
      have HL := (Finset.mem_Icc.mp hP).2
      have H := hPr.two_le
      omega
    simp [prattLabelRenewalProfile,prattLabelExpPrimeSum,H]

theorem pratt_label_profile_intervalIntegrable (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1)
    (u v : ℝ) : IntervalIntegrable (prattLabelRenewalProfile (labelCost g)) volume u v := by
  let f := prattLabelRenewalProfile (labelCost g)
  have hI : IntegrableOn f (uIcc u v) := by
    have HB : IntegrableOn (fun _ : ℝ=>(8:ℝ)) (uIcc u v) volume :=
      integrableOn_const.mpr (Or.inr (isCompact_uIcc (a:=u) (b:=v)).measure_lt_top)
    refine Integrable.mono' HB (pratt_label_profile_measurable _).aestronglyMeasurable ?_
    exact ae_of_all _ (fun t=>by rw [Real.norm_eq_abs]; exact pratt_label_profile_bound_all g hg t)
  exact hI.intervalIntegrable

theorem pratt_label_mean_continuousOn (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) :
    ContinuousOn (prattLabelRenewalMean (labelCost g)) (Ici 4) := by
  unfold prattLabelRenewalMean
  exact (intervalIntegral.continuous_primitive (pratt_label_profile_intervalIntegrable g hg) 0).continuousOn.div
    continuousOn_id (fun u hu=>by have : 4≤u := hu; linarith)

theorem pratt_label_mean_derivative (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1)
    (u : ℝ) (hu : 0<u) (hU : u∉prattLabelLogJumps) :
    HasDerivAt (prattLabelRenewalMean (labelCost g))
      ((prattLabelRenewalProfile (labelCost g) u-prattLabelRenewalMean (labelCost g) u)/u) u := by
  let r := prattLabelRenewalProfile (labelCost g)
  have HM : StronglyMeasurableAtFilter r (𝓝 u) volume :=
    (pratt_label_profile_measurable (labelCost g)).stronglyMeasurable.stronglyMeasurableAtFilter
  have HP := intervalIntegral.integral_hasDerivAt_right (pratt_label_profile_intervalIntegrable g hg 0 u)
    HM (pratt_label_profile_continuousAt (labelCost g) u hu hU)
  convert HP.div (hasDerivAt_id u) hu.ne' using 1
  unfold prattLabelRenewalMean
  simp only [id_eq,mul_one]
  field_simp [hu.ne']
  <;> ring_nf <;> simp

#print axioms pratt_label_mean_derivative
end
end Pratt
