import Suite.PrattResumeLabelDepthMarkedRootRecursion
import Suite.PrattResumeLabelDepthAbelMixture
import Suite.PrattResumeLabelDepthPrimeNormRate
import Suite.PrattResumeLabelDepthMarkedMassTight
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem pratt_label_range_average_as_real_prefix (F : ℕ→ℝ) (n : ℕ) (hn : 1<n) :
    prattLabelRangePrimeAverage F n=
      (∑ q∈prattLabelExpPrimeCut (Real.log ((n-1:ℕ):ℝ)),F q)/
      ((prattLabelExpPrimeCut (Real.log ((n-1:ℕ):ℝ))).card:ℝ) := by
  have hN : 0<n-1 := by omega
  have hv : 0<((n-1:ℕ):ℝ) := by exact_mod_cast hN
  have he : prattLabelExpPrimeCut (Real.log ((n-1:ℕ):ℝ))=(Finset.range n).filter Nat.Prime := by
    rw [←pratt_label_depth_prime_range_exact,Real.exp_log hv,Nat.floor_natCast,Nat.sub_add_cancel (by omega : 1≤n)]
  rw [he]
  rfl

theorem pratt_label_marked_abel_boundary_bounded (H : PrattLabelsExternalH) :
    ∀ᶠ m : ℕ in atTop,prattLabelMarkedLogWeight m * prattLabelRangePrimeCount m≤(4:ℝ) := by
  obtain ⟨L,hL,hMain⟩:=pratt_labels_depth_prime_normalization_rate H
  have hZero := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2/5)
  have hZ : Tendsto (fun v : ℝ=>L*v^(-(2/5:ℝ))) atTop (𝓝 0) := by simpa only [mul_zero] using hZero.const_mul L
  have hAt : Tendsto (fun m : ℕ=>Real.log (m:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hBound : ∀ᶠ v : ℝ in atTop, |v*Real.exp (-v)*((prattLabelExpPrimeCut v).card:ℝ)-1|≤1 := by
    filter_upwards [hMain,hZ.eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1))]
      with v hv hv'
    exact hv.trans hv'
  filter_upwards [hAt.eventually hBound,eventually_ge_atTop 2] with m hM hm
  let v := Real.log (m:ℝ)
  have hm' : (1:ℝ)<m := by exact_mod_cast (show 1<m by omega)
  have hm₀ : (0:ℝ)<m := by linarith
  have hM' := (abs_le.mp hM).2
  change v*Real.exp (-v)*((prattLabelExpPrimeCut v).card:ℝ)-1≤1 at hM'
  have hExp : Real.exp (-v)=((m:ℝ))⁻¹ := by rw [Real.exp_neg,show Real.exp v=(m:ℝ) from Real.exp_log hm₀]
  rw [hExp] at hM'
  have hCard : prattLabelRangePrimeCount m≤((prattLabelExpPrimeCut v).card:ℝ) := by
    have he : prattLabelExpPrimeCut v=(Finset.range (m+1)).filter Nat.Prime := by
      rw [←pratt_label_depth_prime_range_exact,show Real.exp v=(m:ℝ) from Real.exp_log hm₀,Nat.floor_natCast]
    rw [he]; unfold prattLabelRangePrimeCount
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
  have hv : 0≤v := Real.log_nonneg (by linarith)
  have hM'' : v*(m:ℝ)⁻¹*prattLabelRangePrimeCount m≤2 :=
    (mul_le_mul_of_nonneg_left hCard (by positivity)).trans (by linarith)
  rw [pratt_label_marked_log_weight_exact m hm]
  have hRatio : 1/((m:ℝ)-1)≤2/(m:ℝ) := by
    apply (div_le_div_iff₀ (sub_pos.mpr hm') hm₀).mpr
    have H : (2:ℝ)≤m := by exact_mod_cast hm
    linarith
  have hP := mul_le_mul_of_nonneg_left hRatio (show 0≤v*prattLabelRangePrimeCount m by
    unfold prattLabelRangePrimeCount; positivity)
  change v/((m:ℝ)-1)*prattLabelRangePrimeCount m≤4
  calc
    _ = (v*prattLabelRangePrimeCount m)*(1/((m:ℝ)-1)) := by ring
    _ ≤ (v*prattLabelRangePrimeCount m)*(2/(m:ℝ)) := hP
    _ = 2*(v*(m:ℝ)⁻¹*prattLabelRangePrimeCount m) := by ring
    _ ≤ _ := by linarith

theorem pratt_label_marked_abel_window_exact (u s t : ℝ) (hu : 0<u) (ht : t≤1) :
    (prattLabelExpPrimeCut u).filter (fun q : ℕ=>s<prattLabelChildMass u q ∧ prattLabelChildMass u q≤t)=
      (Finset.Ico (⌊Real.exp (s*u)⌋₊+1) (⌊Real.exp (t*u)⌋₊+1)).filter Nat.Prime := by
  ext q
  rw [Finset.mem_filter,Finset.mem_filter]
  by_cases hp : q.Prime
  · have hqp : (0:ℝ)<q := by exact_mod_cast hp.pos
    have hCompar (a : ℝ) : q≤⌊Real.exp (a*u)⌋₊↔prattLabelChildMass u q≤a := by
      rw [Nat.le_floor_iff (Real.exp_pos _).le,←Real.log_le_log_iff hqp (Real.exp_pos _),
        Real.log_exp,prattLabelChildMass,div_le_iff₀ hu]
    have hMono : ⌊Real.exp (t*u)⌋₊≤⌊Real.exp u⌋₊ :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
    simp only [prattLabelExpPrimeCut,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ico,hp,and_true]
    rw [←not_le,←hCompar,←hCompar]
    constructor
    · exact fun h=>⟨by omega,by omega⟩
    · exact fun h=>⟨⟨hp.pos,by omega⟩,by omega,by omega⟩
  · simp only [prattLabelExpPrimeCut,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ico,hp,and_false,false_and]
  
#print axioms pratt_label_marked_abel_boundary_bounded
#print axioms pratt_label_marked_abel_window_exact
end
end Pratt
