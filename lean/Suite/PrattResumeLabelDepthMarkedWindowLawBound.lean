import Suite.PrattResumeLabelDepthActualAbelInterval
import Suite.PrattResumeLabelDepthMarkedNormalizedMargin
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2100000

def prattLabelMarkedTotal (u : ℝ) : ℝ :=
  ∑ q∈prattLabelExpPrimeCut u,prattLabelMarkedLawWeight q

theorem pratt_label_marked_total_tendsto :
    Tendsto (fun u=>prattLabelMarkedTotal u/u) atTop (𝓝 1) := by
  have h := pratt_labels_depth_marked_mass_first_margin 1 zero_le_one le_rfl
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
  have hup : 0<u := by linarith
  have he :
      (prattLabelExpPrimeCut u).filter (fun q : ℕ=>Real.log (q:ℝ)/u≤1)=prattLabelExpPrimeCut u := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    change prattLabelChildMass u q≤1
    rw [←pratt_label_marked_law_position_exact u hup hq]
    exact (prattLabelMarkedLawPosition u q).property.2
  simp only [prattLabelMarkedMassBelow,he,prattLabelMarkedTotal,prattLabelMarkedLawWeight]

theorem pratt_label_marked_total_atTop : Tendsto prattLabelMarkedTotal atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  filter_upwards [pratt_label_marked_total_tendsto.eventually
      (Ici_mem_nhds (show (1/2:ℝ)<1 by norm_num)),
    eventually_ge_atTop (max 1 (2*K))] with u hM hu
  have hup : 0<u := by linarith [(le_max_left (1:ℝ) (2*K)).trans hu]
  have hM' := (le_div_iff₀ hup).mp (show 1/2≤prattLabelMarkedTotal u/u from hM)
  linarith only [hM',(le_max_right (1:ℝ) (2*K)).trans hu]

theorem pratt_label_marked_atomic_window_integral (B : ℕ→ℝ) (u s t : ℝ)
    (hu : 0<u) (hZ : 0<prattLabelMarkedTotal u) (F : ℝ→ℝ) :
    let M := prattLabelNormalizedMarkedLaw B u
    let S : Set (Icc (0:ℝ) 1×ℝ) := {z | z.1.val∈Ioc s t}
    let A := (prattLabelExpPrimeCut u).filter (fun q=>s<prattLabelChildMass u q ∧ prattLabelChildMass u q≤t)
    (∫ z in S,F z.2 ∂(M:Measure (Icc (0:ℝ) 1×ℝ)))=
      (∑ q∈A,prattLabelMarkedLawWeight q*F (B q))/prattLabelMarkedTotal u := by
  dsimp only
  let Q := prattLabelExpPrimeCut u
  let X := Icc (0:ℝ) 1×ℝ
  let S : Set X := {z | z.1.val∈Ioc s t}
  have hS : MeasurableSet S := (measurable_subtype_coe.comp measurable_fst) measurableSet_Ioc
  change 0<∑ q∈prattLabelExpPrimeCut u,prattLabelMarkedLawWeight q at hZ
  rw [←integral_indicator hS,prattLabelNormalizedMarkedLaw,dif_pos hZ,
    pratt_label_finite_atomic_probability_integral]
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  have he : (prattLabelMarkedLawPosition u q).val=prattLabelChildMass u q :=
    pratt_label_marked_law_position_exact u hu hq
  by_cases hh : s<prattLabelChildMass u q ∧ prattLabelChildMass u q≤t
  · have hh' : (prattLabelMarkedLawPosition u q,B q)∈S := by
      change (prattLabelMarkedLawPosition u q).val∈Ioc s t
      rw [he]
      exact hh
    simp only [indicator_of_mem hh',if_pos hh]
  · have hh' : (prattLabelMarkedLawPosition u q,B q)∉S := by
      change (prattLabelMarkedLawPosition u q).val∉Ioc s t
      rw [he]
      exact hh
    simp only [indicator_of_not_mem hh',if_neg hh,mul_zero]

theorem pratt_label_marked_interval_normalized_bound (H : PrattLabelsExternalH)
    (B : ℕ→ℝ) (F : ℝ→ℝ) (s t D : ℝ) (hs : 0<s) (hst : s<t) (ht : t≤1) (hD : 0≤D)
    (hF : ∀ᶠ u : ℝ in atTop,
      |(∑ q∈prattLabelExpPrimeCut u,F (B q))/((prattLabelExpPrimeCut u).card:ℝ)|≤D) :
    ∀ᶠ u : ℝ in atTop,
      let M := (prattLabelNormalizedMarkedLaw B u:Measure (Icc (0:ℝ) 1×ℝ))
      let S : Set (Icc (0:ℝ) 1×ℝ) := {z | z.1.val∈Ioc s t}
      |∫ z in S,F z.2 ∂M|≤D*(M.real S+8/prattLabelMarkedTotal u) := by
  have hh := pratt_label_marked_actual_abel_interval H (fun q=>F (B q)) s t D hs hst ht hD hF
  filter_upwards [hh,pratt_label_marked_total_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (1:ℝ)] with u huA hZ hu
  have hup : 0<u := by linarith
  have hZ' : 0<prattLabelMarkedTotal u := by linarith
  intro M S
  let A := (prattLabelExpPrimeCut u).filter (fun q=>s<prattLabelChildMass u q ∧ prattLabelChildMass u q≤t)
  have ha (q : ℕ) (hq : q∈A) : prattLabelMarkedLawWeight q=prattLabelMarkedLogWeight q := by
    unfold prattLabelMarkedLawWeight
    exact (pratt_label_marked_log_weight_exact q ((Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.two_le)).symm
  have hF : (∫ z in S,F z.2 ∂M)=(∑ q∈A,prattLabelMarkedLogWeight q*F (B q))/prattLabelMarkedTotal u := by
    rw [pratt_label_marked_atomic_window_integral B u s t hup hZ' F]
    exact congrArg (· /prattLabelMarkedTotal u) (Finset.sum_congr rfl (fun q hq=>by rw [ha q hq]))
  have hm : M.real S=(∑ q∈A,prattLabelMarkedLogWeight q)/prattLabelMarkedTotal u := by
    have G := pratt_label_marked_atomic_window_integral B u s t hup hZ' (fun _=>1)
    change (∫ _ in S,(1:ℝ) ∂M)=(∑ q∈A,prattLabelMarkedLawWeight q*1)/prattLabelMarkedTotal u at G
    rw [setIntegral_const,smul_eq_mul,mul_one] at G
    exact G.trans (congrArg (· /prattLabelMarkedTotal u) (Finset.sum_congr rfl (fun q hq=>by rw [mul_one,ha q hq])))
  rw [hF,hm,abs_div,abs_of_pos hZ']
  exact (div_le_div_of_nonneg_right huA hZ'.le).trans_eq (by ring)

#print axioms pratt_label_marked_interval_normalized_bound
end
end Pratt
