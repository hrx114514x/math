import Suite.PrattResumeLabelCenteredGlobalRec
import Suite.PrattResumeLabelCenteredQualifiedContract
import Suite.PrattResumeLabelCenteredContractParams
import Suite.PrattResumeLabelBootstrapIterate
namespace Pratt
open Filter MeasureTheory
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 2300000

theorem pratt_labels_centered_bootstrap_step (H : PrattLabelsExternalH)
    (β β' B : ℝ) (hβ : 0≤β) (hββ' : β<β') (hGap : β'<(1+β)/2) (hB : 0≤B) :
    ∃ K : ℝ,0≤K ∧ ∀ (g : ℕ→ℝ) (c u : ℝ), (∀ q,q.Prime→|g q|≤1)→|c|≤8→
      Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 c) →
      (∀ t,0≤t→prattLabelCenteredActualMoment g c t≤B*(1+t)^(1-β)) → 0≤u →
      prattLabelCenteredActualMoment g c u≤K*(1+u)^(1-β') := by
  let d := 1-β'
  let a := (β'-β/2+1/2)/2
  have hβ' : β<1 := by linarith
  have hd : 0<d := by unfold d; linarith
  have ha : 0<a := by unfold a; linarith
  have ha' : a<1/2 := by unfold a; linarith
  have hGap' : 1-a-β/2<d := by unfold a d; linarith
  have hGap'' : (1-β)/2<d := by unfold d; linarith
  obtain ⟨ℓ,ν,T,hℓ,hℓ',hν,hT,HT⟩:=pratt_label_choose_bootstrap_contract d hd
  obtain ⟨C,hC,HC⟩:=pratt_labels_centered_global_recurrence H a B β d ν ℓ ha ha' hB hβ hβ' hd hν hℓ hℓ' hGap' hGap''
  obtain ⟨V,HV⟩:=eventually_atTop.mp HC
  let U₀ := max T V
  have hU₀ : 0<U₀ := hT.trans_le (le_max_left _ _)
  exact pratt_label_centered_qualified_contract B β d U₀ ((1+ν)/ℓ) C ((1+ν)*ν)
    hd hU₀ (by positivity) hC (by positivity) (HT U₀ (le_max_left _ _))
    (fun g c hg hc hCv hM u hu=>HV u ((le_max_right _ _).trans hu) g c hg hc hCv hM)

theorem pratt_labels_centered_bootstrap (H : PrattLabelsExternalH) (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ,0≤K ∧ ∀ (g : ℕ→ℝ) (c u : ℝ), (∀ q,q.Prime→|g q|≤1)→|c|≤8→
      Tendsto (prattLabelRenewalProfile (labelCost g)) atTop (𝓝 c) →
      0≤u → prattLabelCenteredActualMoment g c u≤K*(1+u)^ε := by
  let G := {x : (ℕ→ℝ)×ℝ // (∀ q,q.Prime→|x.1 q|≤1) ∧ |x.2|≤8 ∧
    Tendsto (prattLabelRenewalProfile (labelCost x.1)) atTop (𝓝 x.2)}
  let A (x : G) := prattLabelCenteredActualMoment x.val.1 x.val.2
  obtain ⟨D,hD,HD⟩:=pratt_label_centered_base_moment
  have hBase : prattCenteredMomentRate A 0 := by
    refine ⟨D,hD.le,fun x u hu=>?_⟩
    simpa only [sub_zero,Real.rpow_one] using HD x.val.1 x.property.1 x.val.2 x.property.2.1 u hu
  have hStep (b b' : ℝ) (hb : 0≤b) (hb' : b<b') (hGap : b'<(1+b)/2)
      (hPrev : prattCenteredMomentRate A b) : prattCenteredMomentRate A b' := by
    obtain ⟨B,hB,HB⟩:= hPrev
    obtain ⟨K,hK,HK⟩:= pratt_labels_centered_bootstrap_step H b b' B hb hb' hGap hB
    refine ⟨K,hK,fun x u hu=>?_⟩
    exact HK x.val.1 x.val.2 u x.property.1 x.property.2.1 x.property.2.2 (HB x) hu
  obtain ⟨K,hK,HK⟩:=pratt_label_bootstrap_iterate A hBase hStep ε hε
  exact ⟨K,hK,fun g c u hg hc hT hu=>HK ⟨(g,c),hg,hc,hT⟩ u hu⟩

#print axioms pratt_labels_centered_bootstrap_step
#print axioms pratt_labels_centered_bootstrap
end
end Pratt
