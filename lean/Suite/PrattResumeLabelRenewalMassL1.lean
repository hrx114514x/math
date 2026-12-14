import Suite.PrattResumeLabelRenewalMeanSource
import Suite.PrattResumeLabelRenewalMass
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem pratt_label_mass_pair_finite_variation (a K : ℝ)
    (HK : ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
      ∃ c : ℝ,∀ u : ℝ,4≤u→
        |prattLabelRenewalProfile (labelCost g) u-c|≤K*u^(-a)) :
    ∀ (S : Finset ℕ) (u v : ℝ),4≤u→4≤v→
      (∑ q∈S,|prattLabelMass u q-prattLabelMass v q|)≤K*u^(-a)+K*v^(-a) := by
  intro S u v hu hv
  let σ (q : ℕ) : ℝ := if 0≤prattLabelMass u q-prattLabelMass v q then 1 else -1
  let g (q : ℕ) := if q∈S then σ q else 0
  have hg (q : ℕ) (_ : q.Prime) : |g q|≤1 := by
    unfold g σ
    by_cases h : q∈S
    · rw [if_pos h]; split <;> norm_num
    · rw [if_neg h]; norm_num
  obtain ⟨c,hc⟩:=HK g hg
  let R := prattLabelRenewalProfile (labelCost g)
  have H : (∑ q∈S,|prattLabelMass u q-prattLabelMass v q|)=R u-R v := by
    unfold R g
    rw [pratt_label_finite_probe_exact,pratt_label_finite_probe_exact,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [←mul_sub]
    unfold σ
    by_cases h : 0≤prattLabelMass u q-prattLabelMass v q
    · rw [if_pos h,one_mul,abs_of_nonneg h]
    · rw [if_neg h,neg_one_mul,abs_of_neg (lt_of_not_ge h)]
  rw [H]
  have H' : |R u-R v|≤K*u^(-a)+K*v^(-a) := by
    rw [show R u-R v=(R u-c)+(c-R v) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hc u hu) (by rw [abs_sub_comm]; exact hc v hv))
  exact (le_abs_self _).trans H'

/-- Finite-probe duality proves ℓ¹ convergence of the actual prime-label
masses to a positive summable coefficient sequence, with a quantitative
rate and no blanket appeal to a space of measures. -/
theorem pratt_labels_renewal_mass_l1 (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∃ c : ℕ→ℝ,
      (∀ q,0≤c q) ∧ (∀ q,¬q.Prime → c q=0) ∧ Summable c ∧
      (∀ u : ℝ,4≤u→ Summable (fun q=>|prattLabelMass u q-c q|) ∧
        (∑' q,|prattLabelMass u q-c q|)≤K*u^(-a)) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_renewal_mean_source H a ha ha'
  have HS (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) :
      ∃ c : ℝ,∀ u : ℝ,4≤u→|prattLabelRenewalProfile (labelCost g) u-c|≤K*u^(-a) := by
    obtain ⟨c,hc⟩:=HK g hg
    exact ⟨c,fun u hu=>(hc u hu).1⟩
  have HC (q : ℕ) : ∃ z : ℝ,∀ u : ℝ,4≤u→|prattLabelMass u q-z|≤K*u^(-a) :=
    HS (prattLabelTest q) (fun p _=>pratt_label_test_normalized q p)
  choose c hc using HC
  have hTail : Tendsto (fun u : ℝ=>K*u^(-a)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop ha).const_mul K
  have hTc (q : ℕ) : Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _=>norm_nonneg _)) _ hTail
    filter_upwards [eventually_ge_atTop (4:ℝ)] with u hu
    rw [Real.norm_eq_abs]
    exact hc q u hu
  have hNonneg (q : ℕ) : 0≤c q :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hTc q)
      (Filter.Eventually.of_forall (fun u=>pratt_label_mass_nonneg u q))
  have hSupport (q : ℕ) (hq : ¬q.Prime) : c q=0 := by
    have H0 : (fun u=>prattLabelMass u q)=(fun _ : ℝ=>(0:ℝ)) := by
      funext u
      apply pratt_label_mass_support
      exact fun H=>hq (Finset.mem_filter.mp H).2
    exact tendsto_nhds_unique (hTc q) (H0.symm ▸ tendsto_const_nhds)
  have hFiniteC (S : Finset ℕ) : (∑ q∈S,c q)≤8 := by
    have HT : Tendsto (fun u : ℝ=>∑ q∈S,prattLabelMass u q) atTop (𝓝 (∑ q∈S,c q)) :=
      tendsto_finset_sum _ (fun q _=>hTc q)
    apply le_of_tendsto HT
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    let g (q : ℕ) : ℝ := if q∈S then 1 else 0
    have hg (q : ℕ) (_ : q.Prime) : |g q|≤1 := by unfold g; split <;> norm_num
    have H := pratt_label_renewal_profile_bound g hg u hu
    have HE := pratt_label_finite_probe_exact S (fun _=>1) u
    have H' : prattLabelRenewalProfile (labelCost g) u=∑ q∈S,prattLabelMass u q := by
      simpa only [one_mul] using HE
    exact (show (∑ q∈S,prattLabelMass u q)≤|prattLabelRenewalProfile (labelCost g) u| from
      H'.symm.le.trans (le_abs_self _)).trans H
  refine ⟨K,hK,c,hNonneg,hSupport,summable_of_sum_le hNonneg hFiniteC,?_⟩
  intro u hu
  have hFin (S : Finset ℕ) : (∑ q∈S,|prattLabelMass u q-c q|)≤K*u^(-a) := by
    have Ht : Tendsto (fun v : ℝ=>∑ q∈S,|prattLabelMass u q-prattLabelMass v q|)
        atTop (𝓝 (∑ q∈S,|prattLabelMass u q-c q|)) :=
      tendsto_finset_sum _ (fun q _=>(tendsto_const_nhds.sub (hTc q)).abs)
    have Ht' : Tendsto (fun v : ℝ=>K*u^(-a)+K*v^(-a)) atTop (𝓝 (K*u^(-a))) := by
      simpa only [add_zero] using tendsto_const_nhds.add hTail
    apply le_of_tendsto_of_tendsto Ht Ht'
    filter_upwards [eventually_ge_atTop (4:ℝ)] with v hv
    exact pratt_label_mass_pair_finite_variation a K HS S u v hu hv
  have hSum : Summable (fun q=>|prattLabelMass u q-c q|) := summable_of_sum_le
    (fun q=>abs_nonneg _) hFin
  exact ⟨hSum,hSum.tsum_le_of_sum_range_le (fun n=>hFin (Finset.range n))⟩

#print axioms pratt_labels_renewal_mass_l1
end
end Pratt
