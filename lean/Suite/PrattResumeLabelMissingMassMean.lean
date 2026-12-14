import Suite.PrattResumeLabelSmallCoordinates
import Suite.PrattResumeLabelDeficitScaledTail
import Suite.PrattResumeLabelInfiniteDeficit
import Suite.PrattResumeLabelActualDeficitLiminf
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

def prattLabelMeanAbsDeficit (c : ℕ→ℝ) (u : ℝ) : ℝ :=
  (∑ p∈prattLabelExpPrimeCut u,|Real.log u*prattActualMissingMass c p-1|)/
    ((prattLabelExpPrimeCut u).card:ℝ)

theorem pratt_label_missing_mass_mean (H : PrattLabelsExternalH) (c : ℕ→ℝ)
    (hc : ∀ q,0≤c q) (hc₀ : c 0=0) (hCs : Summable c)
    (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (hScalar : ∀ ε : ℝ,0<ε→∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
        (∑ p∈prattLabelExpPrimeCut u,|labelCost g p/Real.log (p:ℝ)-(∑' q,g q*c q)|^2)/
          ((prattLabelExpPrimeCut u).card:ℝ)≤K*u^(-1+ε)) :
    Tendsto (prattLabelMeanAbsDeficit c) atTop (𝓝 0) := by
  obtain ⟨c₁,hc₁,hCS₁,hPos₁,hTc₁,hTail⟩:=pratt_labels_tail_asymptotic_source H
  have hEq₁ : c₁=c := funext (fun q=>tendsto_nhds_unique (hTc₁ q) (hTc q))
  subst c₁
  obtain ⟨c₂,hTc₂,hLow⟩:=pratt_labels_actual_deficit_liminf H
  have hEq₂ : c₂=c := funext (fun q=>tendsto_nhds_unique (hTc₂ q) (hTc q))
  subst c₂
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := min (1/4:ℝ) (ε/16)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hη' : η<1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη₂ : η≤1/4 := min_le_left _ _
  have hη₃ : η≤ε/16 := min_le_right _ _
  have hTInv : 1/(1-η)<1+ε/4 := by
    have h₀ : 0<1-η := by linarith
    have hh : 1/(1-η)≤1+2*η := (div_le_iff₀ h₀).mpr
      (by nlinarith only [mul_nonneg hη.le (show 0≤1-2*η by linarith)])
    exact hh.trans_lt (by linarith)
  obtain ⟨K,hK,HK⟩:=hScalar (η/2) (by positivity)
  have hSmall := pratt_label_small_coordinate_mean_decay H c η K hη hη' hK HK
  have hHigh := (pratt_label_tail_power_normalized c (1-η) (by linarith) hTail).eventually
    (eventually_lt_nhds hTInv)
  filter_upwards [hHigh,hLow (ε/4) (by positivity),
    hSmall.eventually (eventually_lt_nhds (by positivity : 0<ε/4)),
    pratt_labels_prime_count_real_lower H,eventually_ge_atTop (1:ℝ)] with u hHigh hLow hSmall hPop hu
  let P := prattLabelExpPrimeCut u
  let z := u^(1-η)
  let S := Finset.Icc 1 ⌊z⌋₊
  let f (p : ℕ) := ∑ q∈S,|prattLabelRelativeOccurrence p q-c q|
  have hL : 0≤Real.log u := Real.log_nonneg hu
  have hPC : 0<(P.card:ℝ) := (by positivity : 0<Real.exp u/(6*u)).trans_le hPop
  have hz : 0≤z := by unfold z; positivity
  have hPoint (p : ℕ) (hp : p∈P) : |Real.log u*prattActualMissingMass c p-1|≤ε/4+Real.log u*f p := by
    obtain ⟨hp,hpP⟩:=Finset.mem_filter.mp hp
    have hpU : (p:ℝ)≤Real.exp u := (Nat.le_floor_iff (Real.exp_pos u).le).mp (Finset.mem_Icc.mp hp).2
    have hLw := hLow p hpP hpU
    have hv (q : ℕ) : 0≤prattLabelRelativeOccurrence p q := by
      unfold prattLabelRelativeOccurrence
      have hpR : (1:ℝ)≤p := by exact_mod_cast hpP.one_lt.le
      exact div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hpR)
    have hUp := pratt_label_infinite_deficit_upper c (prattLabelRelativeOccurrence p) hv hc hCs S
    change prattActualMissingMass c p≤f p+∑' q,if q∈Finset.Icc 1 ⌊z⌋₊ then 0 else c q at hUp
    rw [pratt_label_deficit_tail_partition c hc₀ z hz] at hUp
    have hUp' := mul_le_mul_of_nonneg_left hUp hL
    have hf : 0≤Real.log u*f p := mul_nonneg hL (Finset.sum_nonneg (fun _ _=>abs_nonneg _))
    change Real.log u*(∑' q : ℕ,if z<(q:ℝ) then c q else 0)<1+ε/4 at hHigh
    exact abs_le.mpr ⟨by linarith only [hLw,hf],by linarith only [hUp',hHigh]⟩
  have hM₀ : 0≤prattLabelMeanAbsDeficit c u :=
    div_nonneg (Finset.sum_nonneg (fun _ _=>abs_nonneg _)) hPC.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hM₀]
  have hM : prattLabelMeanAbsDeficit c u≤ε/4+Real.log u*((∑ p∈P,f p)/(P.card:ℝ)) := by
    apply (div_le_iff₀ hPC).mpr
    calc
      _ ≤ ∑ p∈P,(ε/4+Real.log u*f p) := Finset.sum_le_sum hPoint
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
        field_simp [hPC.ne']
        ring
  change Real.log u*((∑ p∈P,f p)/(P.card:ℝ))<ε/4 at hSmall
  linarith only [hM,hSmall,hε]

#print axioms pratt_label_missing_mass_mean
end
end Pratt
