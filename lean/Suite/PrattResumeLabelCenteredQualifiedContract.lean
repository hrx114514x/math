import Suite.PrattResumeLabelCenteredBaseMoment
import Suite.PrattResumeLabelMomentEnvelope
import Suite.PrattResumeLabelRenewalMeanCalculus

namespace Pratt
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- Uniform actual centered-moment conclusion from exactly the still separate
arithmetic recurrence of the manuscript. -/
theorem pratt_label_centered_qualified_contract
    (B β d U₀ a b ν : ℝ) (hd : 0<d) (hU₀ : 0<U₀) (ha : 0≤a) (hb : 0≤b) (hν : 0≤ν)
    (hContr : a*(1+1/U₀)/(1+d)+ν<1)
    (hRec : ∀ (g : ℕ→ℝ) (c : ℝ), (∀ q,q.Prime→|g q|≤1) → |c|≤8 →
      Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 c) →
      (∀ t,0≤t→prattLabelCenteredActualMoment g c t≤B*(1+t)^(1-β)) →
      ∀ u,U₀≤u →
      prattLabelCenteredActualMoment g c u≤
        a/u*(∫ t in (0:ℝ)..u,prattLabelCenteredActualMoment g c t)+
        ν*prattLabelMomentEnvelope (prattLabelCenteredActualMoment g c) d u*(1+u)^d+b*(1+u)^d) :
    ∃ K : ℝ,0≤K ∧ ∀ (g : ℕ→ℝ) (c u : ℝ), (∀ q,q.Prime→|g q|≤1) → |c|≤8 →
      Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 c) →
      (∀ t,0≤t→prattLabelCenteredActualMoment g c t≤B*(1+t)^(1-β)) → 0≤u →
      prattLabelCenteredActualMoment g c u≤K*(1+u)^d := by
  let ι := { x : (ℕ→ℝ)×ℝ // (∀ q,q.Prime→|x.1 q|≤1) ∧ |x.2|≤8 ∧
    Tendsto (prattLabelRenewalProfile (labelCost x.1)) atTop (𝓝 x.2) ∧
    (∀ t,0≤t→prattLabelCenteredActualMoment x.1 x.2 t≤B*(1+t)^(1-β)) }
  let A (x : ι) := prattLabelCenteredActualMoment x.val.1 x.val.2
  obtain ⟨D,hD,hDb⟩:=pratt_label_centered_base_moment
  have hPos (x : ι) (t : ℝ) : 0≤A x t := by
    unfold A prattLabelCenteredActualMoment prattLabelRenewalProfile prattLabelExpPrimeSum
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have hBase (x : ι) (t : ℝ) (ht : 0≤t) : A x t≤D*(1+t) :=
    hDb x.val.1 x.property.1 x.val.2 x.property.2.1 t ht
  have hInt (x : ι) (t : ℝ) (ht : 0≤t) : IntervalIntegrable (A x) volume 0 t := by
    apply IntegrableOn.intervalIntegrable
    have hB : IntegrableOn (fun _ : ℝ => D*(1+t)) (uIcc 0 t) volume :=
      integrableOn_const.mpr (Or.inr (isCompact_uIcc (a:=0) (b:=t)).measure_lt_top)
    refine Integrable.mono' hB (pratt_label_profile_measurable _).aestronglyMeasurable ?_
    rw [ae_restrict_iff' (measurableSet_uIcc)]
    exact Filter.Eventually.of_forall (fun w hw => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hPos x w)]
      have HW := uIcc_of_le ht ▸ hw
      exact (hBase x w HW.1).trans (mul_le_mul_of_nonneg_left (by linarith [HW.2]) hD.le))
  obtain ⟨K,hK,HK⟩:=pratt_label_moment_envelope_contract A d U₀ D a b ν
    hd hU₀ hD.le ha hb hν hContr (fun x t _=>hPos x t) hBase hInt
    (fun x=>hRec x.val.1 x.val.2 x.property.1 x.property.2.1 x.property.2.2.1 x.property.2.2.2)
  exact ⟨K,hK,fun g c u hg hc hT hM hu=>HK ⟨(g,c),⟨hg,hc,hT,hM⟩⟩ u hu⟩

#print axioms pratt_label_centered_qualified_contract
end
end Pratt
