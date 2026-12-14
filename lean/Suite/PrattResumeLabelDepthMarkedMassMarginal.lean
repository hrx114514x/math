import Suite.PrattResumeLabelMertensProfile
import Suite.PrattResumeLabelArbitraryRenewalBounds
import Suite.PrattResumeLabelDepthFirst
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1600000

def prattLabelMarkedMassBelow (u t : ℝ) : ℝ :=
  (∑ q∈(prattLabelExpPrimeCut u).filter (fun q : ℕ=>Real.log (q:ℝ)/u≤t),
      Real.log (q:ℝ)/((q:ℝ)-1))/u

theorem pratt_label_marked_log_mass_prefix (v : ℝ) (hv : 1≤v) :
    |(∑ q∈prattLabelExpPrimeCut v,Real.log (q:ℝ)/((q:ℝ)-1))-v|≤
      prattLabelMertensError+4*(∑' n : ℕ,1/(n:ℝ)^(3/2:ℝ)) := by
  let V := (fun q : ℕ=>Real.log (q:ℝ))
  have hQ := pratt_label_mertens_real_profile v hv
  have hD := pratt_label_renewal_arbitrary_correction V 1 (by norm_num)
    (fun q hq=>by rw [one_mul,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hq.one_lt.le))]) v
  rw [mul_one] at hD
  have he :
    (∑ q∈prattLabelExpPrimeCut v,Real.log (q:ℝ)/((q:ℝ)-1))=
      prattLabelPrimeLogRealPrefix v+prattLabelRenewalCorrection V v := by
    unfold prattLabelPrimeLogRealPrefix prattLabelPrimeLogPrefix prattLabelRenewalCorrection
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hp := (Finset.mem_filter.mp hq).2
    have hQ : 0<(q:ℝ) := by exact_mod_cast hp.pos
    have hQ' : 0<(q:ℝ)-1 := sub_pos.mpr (show (1:ℝ)<q by exact_mod_cast hp.one_lt)
    unfold V
    field_simp [hQ.ne',hQ'.ne'] <;> ring
  rw [he,show prattLabelPrimeLogRealPrefix v+prattLabelRenewalCorrection V v-v=
    (prattLabelPrimeLogRealPrefix v-v)+prattLabelRenewalCorrection V v by ring]
  exact (abs_add_le _ _).trans (add_le_add hQ hD)

theorem pratt_labels_depth_marked_mass_first_margin (t : ℝ) (ht : 0≤t) (ht' : t≤1) :
    Tendsto (fun u : ℝ=>prattLabelMarkedMassBelow u t) atTop (𝓝 t) := by
  rcases eq_or_lt_of_le ht with rfl | ht₀
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    have hu₀ : 0<u := by linarith
    have hP : (prattLabelExpPrimeCut u).filter (fun q : ℕ=>Real.log (q:ℝ)/u≤0)=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro q hq
      obtain ⟨hm,hL⟩:=Finset.mem_filter.mp hq
      have hq' := (Finset.mem_filter.mp hm).2
      have H := Real.log_pos (show (1:ℝ)<q by exact_mod_cast hq'.one_lt)
      exact (not_le_of_gt (div_pos H hu₀)) hL
    simp [prattLabelMarkedMassBelow,hP]
  let K := prattLabelMertensError+4*(∑' n : ℕ,1/(n:ℝ)^(3/2:ℝ))
  have hV : Tendsto (fun u : ℝ=>t*u) atTop atTop := tendsto_id.const_mul_atTop ht₀
  have hD : Tendsto (fun u : ℝ=>K/u) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul K
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
    (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
  filter_upwards [hV.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (1:ℝ)] with u hv hu
  have hu₀ : 0<u := by linarith
  have he : (prattLabelExpPrimeCut u).filter (fun q : ℕ=>Real.log (q:ℝ)/u≤t)=prattLabelExpPrimeCut (t*u) := by
    ext q
    constructor
    · intro h
      obtain ⟨h,hq⟩:=Finset.mem_filter.mp h
      obtain ⟨h,hp⟩:=Finset.mem_filter.mp h
      have hU := (div_le_iff₀ hu₀).mp hq
      have H := Real.exp_le_exp.mpr hU
      rw [Real.exp_log (by exact_mod_cast hp.pos)] at H
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,(Nat.le_floor_iff (Real.exp_pos _).le).mpr H⟩,hp⟩
    · intro h
      obtain ⟨h,hp⟩:=Finset.mem_filter.mp h
      have hU := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp h).2
      have hV := (Real.log_le_log (by exact_mod_cast hp.pos) hU).trans_eq (Real.log_exp (t*u))
      have hh := mul_le_mul_of_nonneg_right ht' hu₀.le
      rw [one_mul] at hh
      have hU' : (q:ℝ)≤Real.exp u := hU.trans (Real.exp_le_exp.mpr hh)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hp.pos,(Nat.le_floor_iff (Real.exp_pos _).le).mpr hU'⟩,hp⟩,(div_le_iff₀ hu₀).mpr hV⟩
  unfold prattLabelMarkedMassBelow
  rw [he]
  let X := ∑ q∈prattLabelExpPrimeCut (t*u),Real.log (q:ℝ)/((q:ℝ)-1)
  change ‖X/u-t‖≤_
  rw [show X/u-t=(X-t*u)/u by field_simp [hu₀.ne'] <;> ring,
    Real.norm_eq_abs,abs_div,abs_of_pos hu₀]
  exact div_le_div_of_nonneg_right (pratt_label_marked_log_mass_prefix (t*u) hv) hu₀.le

#print axioms pratt_labels_depth_marked_mass_first_margin
end
end Pratt
