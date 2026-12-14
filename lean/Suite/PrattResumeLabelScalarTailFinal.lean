import Suite.PrattResumeLabelCenteredBootstrapFinal
import Suite.PrattResumeLabelScalarTransfer
import Suite.PrattResumeLabelPositiveBalanceKernel
import Suite.PrattResumeLabelCenteredInnerCancel
import Suite.PrattResumeLabelRenewalMeasureSource
namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2400000

/-- The first two assertions of the manuscript's principal theorem, on one
and the same strictly positive finite limiting prime measure. The absolute
error constant statement is separate. -/
theorem pratt_labels_scalar_and_tail (H : PrattLabelsExternalH) :
    ∃ c : ℕ→ℝ,(∀ q,0≤c q) ∧ (∀ q,¬q.Prime→c q=0) ∧ Summable c ∧
      (∀ q,q.Prime→0<c q) ∧
      (∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) ∧
      ∀ ε : ℝ,0<ε→
        (∃ K : ℝ,0<K ∧ ∀ᶠ x : ℝ in atTop,
          ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
            (∑ p∈((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime),
                |labelCost g p/Real.log (p:ℝ)-(∑' q,g q*c q)|^2)/
              (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card:ℝ)≤K*(Real.log x)^(-1+ε)) ∧
        (∃ K : ℝ,0<K ∧ ∀ z : ℝ,3≤z →
          Summable (fun q : ℕ=>if z<(q:ℝ) then |c q-prattLabelRootModel q| else 0) ∧
          (∑' q : ℕ,if z<(q:ℝ) then |c q-prattLabelRootModel q| else 0)≤
            K*(Real.log z)^(-(3/2:ℝ)+ε)) := by
  obtain ⟨c,hC,hP,hSum,hTc,hBalance,hTail⟩:=pratt_labels_sharp_tail_all_eps H
  obtain ⟨c',hC',hSum',hStrict,hTc',_⟩:=pratt_labels_positive_balance_kernel H
  have hId : c'=c := funext (fun q=>tendsto_nhds_unique (hTc' q) (hTc q))
  subst c'
  obtain ⟨A,hA,c',hC',hP',hSum',hL1,hModel⟩:=pratt_labels_renewal_measure_source H (1/4) (by norm_num) (by norm_num)
  have hTc' := pratt_label_mass_limit_from_l1 (1/4) A (by norm_num) c' hL1
  have hId : c'=c := funext (fun q=>tendsto_nhds_unique (hTc' q) (hTc q))
  subst c'
  obtain ⟨L,hL,HL⟩:=pratt_labels_centered_cancellation_source H (1/4) (by norm_num) (by norm_num)
  have hCv (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) :
      |∑' q,g q*c q|≤8 ∧ Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 (∑' q,g q*c q)) := by
    have hNorm := hModel g hg
    have hT : Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 (∑' q,g q*c q)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have HZ : Tendsto (fun u:ℝ=>A*u^(-(1/4:ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul A
      have HU : ∀ᶠ u : ℝ in atTop, ‖prattLabelRenewalProfile (labelCost g) u-(∑' q,g q*c q)‖≤
          A*u^(-(1/4:ℝ)) := by
        filter_upwards [eventually_ge_atTop (4:ℝ)] with u hu
        simpa only [Real.norm_eq_abs] using hNorm.2 u hu
      exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) HU HZ
    obtain ⟨d,hd,hdT,_⟩ := HL g hg
    exact ⟨(tendsto_nhds_unique hT hdT).symm ▸ hd,hT⟩
  refine ⟨c,hC,hP,hSum,hStrict,hTc,?_⟩
  intro ε hε
  refine ⟨?_,hTail ε hε⟩
  obtain ⟨B,hB,HB⟩:=pratt_labels_centered_bootstrap H ε hε
  obtain ⟨K,hK,HK⟩:=pratt_labels_real_scalar_transfer H B ε hB hε
  refine ⟨K,hK,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually HK,eventually_ge_atTop (1:ℝ)] with x hX hx
  intro g hg
  obtain ⟨hc,hT⟩:=hCv g hg
  have Hr := hX g (∑' q,g q*c q) hg hc (fun t ht=>HB g _ t hg hc hT ht)
  unfold prattLabelExpPrimeCut at Hr
  rw [Real.exp_log (by linarith : 0<x)] at Hr
  exact Hr

#print axioms pratt_labels_scalar_and_tail
end
end Pratt
