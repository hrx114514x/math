import Suite.PrattResumeLabelTransportFiniteError
import Suite.PrattResumeLabelWassFirstInterval
import Suite.PrattResumeLabelCenteredCancel
import Mathlib.Analysis.SpecificLimits.Basic

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Classical Interval Topology
noncomputable section
set_option maxHeartbeats 2900000

def prattLabelWassChildWeight (s : ℝ) (f : ℕ→ℝ) (r : ℕ) : ℝ :=
  if Real.exp s<(r:ℝ) then ∑ q∈((r-1).divisors.filter Nat.Prime),f q else 0

theorem pratt_label_transport_profile_exact (s v : ℝ) (hsv : s≤v) (f : ℕ→ℝ) :
    prattLabelRenewalProfile (prattLabelWassChildWeight s f) v=
      Real.exp (-v)*(prattLabelFirstPrefix ⌊Real.exp v⌋₊ f-prattLabelFirstPrefix ⌊Real.exp s⌋₊ f) := by
  let P := prattLabelExpPrimeCut v
  let Q := prattLabelExpPrimeCut s
  let F (r : ℕ) := ∑ q∈((r-1).divisors.filter Nat.Prime),f q
  have H (r : ℕ) (hr : r∈P) : r∈Q ↔ (r:ℝ)≤Real.exp s := by
    have HI := Finset.mem_filter.mp hr
    have Hr := Finset.mem_Icc.mp HI.1
    simp only [Q,prattLabelExpPrimeCut,Finset.mem_filter,Finset.mem_Icc,
      Nat.le_floor_iff (Real.exp_pos s).le,HI.2,and_true,Hr.1,true_and]
  have hSub : Q⊆P := by
    intro r hr
    have HI := Finset.mem_filter.mp hr
    have Hr := Finset.mem_Icc.mp HI.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Hr.1,
      Hr.2.trans (Nat.floor_mono (Real.exp_le_exp.mpr hsv))⟩,HI.2⟩
  change Real.exp (-v)*(∑ p∈P,prattLabelWassChildWeight s f p)=
    Real.exp (-v)*((∑ p∈P,F p)-(∑ p∈Q,F p))
  congr 1
  have HD : (∑ p∈P,F p)-(∑ p∈Q,F p)=∑ p∈P\Q,F p := by
    have HH : (∑ p∈P\Q,F p)+(∑ p∈Q,F p)=∑ p∈P,F p := Finset.sum_sdiff hSub
    linarith
  have HL : (∑ p∈P,prattLabelWassChildWeight s f p)=
      ∑ p∈P.filter (fun p : ℕ=>Real.exp s<(p:ℝ)),F p := by
    rw [Finset.sum_filter]
    rfl
  rw [HL,HD]
  congr 1
  ext r
  simp only [Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · intro hr; exact ⟨hr.1,fun HH=>not_le_of_gt hr.2 ((H r hr.1).mp HH)⟩
  · intro hr; exact ⟨hr.1,lt_of_not_ge (fun HH=>hr.2 ((H r hr.1).mpr HH))⟩

theorem pratt_label_transport_child_weight_summable (s : ℝ) (f : ℕ→ℝ)
    (hf : ∀ q : ℕ,Real.exp s<(q:ℝ)→f q=0) :
    Summable (fun r=>prattLabelWassChildWeight s f r*prattLabelRootModel r) := by
  let U := Finset.Icc 1 ⌊Real.exp s⌋₊
  let L := ∑ q∈U,|f q|
  have hL : 0≤L := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have H (r : ℕ) : |prattLabelWassChildWeight s f r|≤L := by
    unfold prattLabelWassChildWeight
    split
    · let S := (r-1).divisors.filter Nat.Prime
      have hEq : (∑ q∈S,f q)=∑ q∈S∩U,f q := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro q hq hW
        have hp := (Finset.mem_filter.mp hq).2
        apply hf
        apply lt_of_not_ge
        intro hf'
        exact hW (Finset.mem_inter.mpr ⟨hq,Finset.mem_Icc.mpr ⟨hp.pos,Nat.le_floor hf'⟩⟩)
      rw [hEq]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _=>abs_nonneg _))
    · simpa using hL
  apply Summable.of_abs
  apply Summable.of_nonneg_of_le (fun r=>abs_nonneg _) _ (pratt_label_root_model_summable.mul_left L)
  intro r
  rw [abs_mul,abs_of_nonneg (pratt_label_root_model_nonneg _)]
  exact mul_le_mul_of_nonneg_right (H r) (pratt_label_root_model_nonneg _)

theorem pratt_label_transport_window_tendsto (s : ℝ) (f : ℕ→ℝ)
    (hf : ∀ q : ℕ,Real.exp s<(q:ℝ)→f q=0) :
    Tendsto (fun V : ℝ=>∑ q∈prattLabelRootWindow s V,
      prattLabelWassChildWeight s f q*prattLabelRootModel q) atTop
      (𝓝 (∑' q,prattLabelWassChildWeight s f q*prattLabelRootModel q)) := by
  let g (q : ℕ) := prattLabelWassChildWeight s f q*prattLabelRootModel q
  have hV : Tendsto (fun V : ℝ=>⌊Real.exp V⌋₊+1) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro N
    obtain ⟨V,hV⟩:=tendsto_atTop_atTop.mp Real.tendsto_exp_atTop (N:ℝ)
    exact ⟨V,fun w hw=>Nat.le_step (Nat.le_floor (hV w hw))⟩
  refine ((pratt_label_transport_child_weight_summable s f hf).hasSum.tendsto_sum_nat.comp hV).congr ?_
  intro V
  symm
  change (∑ q∈prattLabelRootWindow s V,g q)=∑ q∈Finset.range (⌊Real.exp V⌋₊+1),g q
  apply Finset.sum_subset
  · intro q hq
    obtain ⟨hp,_⟩:=Finset.mem_filter.mp hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
  · intro q hq hqF
    by_cases hP : q.Prime
    · have hC : ¬Real.exp s<(q:ℝ) := by
        intro HH
        have hq₀ : (0:ℝ)<q := by exact_mod_cast hP.pos
        have ZL := Real.log_lt_log (Real.exp_pos s) HH
        rw [Real.log_exp] at ZL
        exact hqF (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hP.pos,Nat.le_of_lt_succ (Finset.mem_range.mp hq)⟩,hP⟩,ZL⟩)
      simp [g,prattLabelWassChildWeight,hC]
    · simp [g,prattLabelRootModel,hP]

theorem pratt_labels_transport_signed_source (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ s : ℝ,4≤s → ∀ f : ℕ→ℝ,
      (∀ q : ℕ,q.Prime → |f q|≤Real.log (q:ℝ)) →
      (∀ q : ℕ,Real.exp s<(q:ℝ)→f q=0) →
      |(∑' q,prattLabelWassChildWeight s f q*prattLabelRootModel q)-
        prattLabelPrimeChildModel ⌊Real.exp s⌋₊ f/s| ≤ K*s^(-a) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_wass_first_interval H a ha ha'
  let C := prattLabelCenteredCancelConstant
  have hC : 0≤C := by
    unfold C prattLabelCenteredCancelConstant
    have H := pratt_label_mertens_error_nonneg
    have HC : 0≤∑' q : ℕ,1/(q:ℝ)^(3/2:ℝ) := tsum_nonneg (fun _=>by positivity)
    linarith
  refine ⟨4*K+2*K/a+(1+C),by positivity,?_⟩
  intro s hs f hF hS
  let A := prattLabelPrimeChildModel ⌊Real.exp s⌋₊ f
  let g := prattLabelWassChildWeight s f
  have hs₀ : 0<s := by linarith
  have hs₁ : 1≤s := by linarith
  have hG (q : ℕ) (hq : (q:ℝ)≤Real.exp s) : g q=0 := if_neg (not_lt_of_ge hq)
  have hA : |A|≤s+C := by
    have H₀ : |A|≤prattLabelPrimeChildModel ⌊Real.exp s⌋₊ (fun q=>Real.log (q:ℝ)) := by
      unfold A prattLabelPrimeChildModel
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q hq=>?_))
      have hqP := (Finset.mem_filter.mp hq).2
      have HH : 0≤(q:ℝ)-1 := by
        have H : (2:ℝ)≤q := by exact_mod_cast hqP.two_le
        linarith
      rw [abs_div,abs_of_nonneg HH]
      exact div_le_div_of_nonneg_right (hF q hqP) HH
    exact H₀.trans (by have H := (abs_le.mp (pratt_label_log_totient_model s hs₁)).2; linarith)
  have hBound (v : ℝ) (hv : s≤v) : |prattLabelRenewalProfile g v-prattLabelTransportProfileModel s A v|≤
      K*(v^(-a)+Real.exp s*Real.exp (-v)*s^(-a)) := by
    have H := HK s v hs hv f hF hS
    rw [pratt_label_transport_profile_exact s v hv,prattLabelTransportProfileModel]
    let T := prattLabelFirstPrefix ⌊Real.exp v⌋₊ f-prattLabelFirstPrefix ⌊Real.exp s⌋₊ f
    change |Real.exp (-v)*T - A*(1/v-Real.exp s*Real.exp (-v)/s)|≤_
    have hV : Real.exp (-v)*Real.exp v=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    rw [show Real.exp (-v)*T - A*(1/v-Real.exp s*Real.exp (-v)/s) = Real.exp (-v)*
      ((prattLabelFirstPrefix ⌊Real.exp v⌋₊ f-prattLabelFirstPrefix ⌊Real.exp s⌋₊ f)-
      (Real.exp v/v-Real.exp s/s)*A) by
        calc
          _ = Real.exp (-v)*(prattLabelFirstPrefix ⌊Real.exp v⌋₊ f-prattLabelFirstPrefix ⌊Real.exp s⌋₊ f)-
            A*((Real.exp (-v)*Real.exp v)/v-Real.exp s*Real.exp (-v)/s) := by rw [hV]
          _ = _ := by ring]
    rw [abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le).trans_eq (by
      calc
        _ = K*((Real.exp (-v)*Real.exp v)*v^(-a)+Real.exp s*Real.exp (-v)*s^(-a)) := by ring
        _ = _ := by rw [hV,one_mul])
  let W (v : ℝ) := ∑ q∈prattLabelRootWindow s v,g q*prattLabelRootModel q
  let M (v : ℝ) := A*((1/s-1/v)-(1/(2*s^2)-1/(2*v^2)))
  have hW : Tendsto W atTop (𝓝 (∑' q,g q*prattLabelRootModel q)) :=
    pratt_label_transport_window_tendsto s f hS
  have hInv : Tendsto (fun v : ℝ=>1/v) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hInv₂ : Tendsto (fun v : ℝ=>1/(2*v^2)) atTop (𝓝 0) := by
    have H := (hInv.pow 2).const_mul (1/2:ℝ)
    refine (by simpa using H : 
      Tendsto (fun v : ℝ=>(1/2:ℝ)*(1/v)^2) atTop (𝓝 0)).congr (fun v=>by ring)
  have hM : Tendsto M atTop (𝓝 (A*(1/s-1/(2*s^2)))) := by
    unfold M
    simpa only [sub_zero] using ((tendsto_const_nhds.sub hInv).sub
      (tendsto_const_nhds.sub hInv₂)).const_mul A
  have hE : |(∑' q,g q*prattLabelRootModel q) - A*(1/s-1/(2*s^2))|≤(4*K+2*K/a)*s^(-a) := by
    apply le_of_tendsto ((hW.sub hM).abs)
    filter_upwards [eventually_ge_atTop s] with v hv
    exact pratt_label_transport_finite_error s v A K a hs₁ hv hK.le ha g hG hBound
  have hBias : |A*(1/s-1/(2*s^2))-A/s|≤(1+C)*s^(-a) := by
    rw [show A*(1/s-1/(2*s^2))-A/s=-(A/(2*s^2)) by ring,abs_neg,abs_div,abs_of_nonneg (by positivity : 0≤2*s^2)]
    have hOne : 1/s≤s^(-a) := by
      rw [one_div,←Real.rpow_one s,←Real.rpow_neg hs₀.le,Real.rpow_one]
      exact Real.rpow_le_rpow_of_exponent_le hs₁ (by linarith)
    calc
      _ ≤ (s+C)/(2*s^2) := div_le_div_of_nonneg_right hA (by positivity)
      _ ≤ ((1+C)*s)/(2*s^2) := div_le_div_of_nonneg_right
        (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hs₁)]) (by positivity)
      _ = (1+C)*(1/(2*s)) := by field_simp [hs₀.ne'] <;> ring
      _ ≤ (1+C)*(1/s) := mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le hs₀ (by linarith)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hOne (by positivity)
  change |(∑' q,g q*prattLabelRootModel q)-A/s|≤_
  exact (abs_sub_le _ (A*(1/s-1/(2*s^2))) _).trans
    ((add_le_add hE hBias).trans_eq (by ring))

#print axioms pratt_labels_transport_signed_source
end
end Pratt
