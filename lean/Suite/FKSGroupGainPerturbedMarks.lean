import Suite.FKSGroupGainMarkNormalize

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3300000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_dirty_bad_congr (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (Bad New : Finset E→Prop) (s t : Finset E) (hs : Bad s↔New s) (ht : Bad t↔New t) :
    actualDirtyComponents ed h τ σ Bad s t=actualDirtyComponents ed h τ σ New s t := by
  ext c
  unfold actualDirtyComponents
  simp only [Finset.mem_filter,hs,ht]

theorem gain_qualified_bad_congr (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (Bad New : Finset E→Prop) (s t : Finset E) (hs : Bad s↔New s) (ht : Bad t↔New t) :
    samplingActualQualified4 ed h τ σ Bad s t=samplingActualQualified4 ed h τ σ New s t ∧
      samplingActualQualified6 ed h τ σ Bad s t=samplingActualQualified6 ed h τ σ New s t := by
  have H := gain_dirty_bad_congr ed h τ σ Bad New s t hs ht
  constructor
  · unfold samplingActualQualified4
    rw [H]
  · unfold samplingActualQualified6
    rw [H]

theorem gain_eligible_mark_congr (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (Q₁ Q₂ : ∀ s u : Finset E,Finset (highComponentType ed h τ s u))
    (s t u : Finset E) (C : highComponentType ed h τ s t)
    (hs : Q₁ s u=Q₂ s u) (ht : Q₁ t u=Q₂ t u) :
    actualEligibleThirdMark ed h τ Q₁ s t u C ↔ actualEligibleThirdMark ed h τ Q₂ s t u C := by
  unfold actualEligibleThirdMark
  rw [hs,ht]

theorem gain_perturbed_real_marks (ed : E→Finset V) (h x : E→ℝ) (τ σ ω : ℝ)
    (p : Finset E→ℝ) (Bad : Finset E→Prop) (s t : Finset E)
    (C : highComponentType ed h τ s t)
    (hs : 0<p s) (ht : 0<p t) (hp : Law ed p)
    (hω0 : 0≤ω) (hω : ω≤1/10^28)
    (hτ : 0<τ) (hσ : σ<1/5) (hH : (priceHigh h τ Finset.univ).Nonempty)
    (hh : ∀ e,0≤h e) (hne : ∀ e,(ed e).Nonempty)
    (hx : x∈({x | Feasible ed x} : Set (E→ℝ)).extremePoints ℝ)
    (hxp : ∀ e,0<x e) (hi : Function.Injective ed) (hmin : ∀ e,2≤(ed e).card)
    (hFeas : Feasible ed x)
    (hMarg : ∀ e,rankFactor (ed e).card*marginal p e≤(1+ω)*x e)
    (hTest : SamplingTests ed h p Bad τ (σ*τ))
    (hClean : C∉actualDirtyComponents ed h τ σ Bad s t) :
    (SamplingB4StructuralShape ed (priceHigh h τ s) (priceHigh h τ t) C →
      1/50≤sampleBadMass p (fun u=>actualEligibleThirdMark ed h τ (samplingActualQualified4 ed h τ σ Bad) s t u C)) ∧
    (SamplingB6PossibleZeroShape ed h (priceHigh h τ s) (priceHigh h τ t) C →
      1/4≤sampleBadMass p (fun u=>actualEligibleThirdMark ed h τ (samplingActualQualified6 ed h τ σ Bad) s t u C)) := by
  classical
  let q := gainNormalizedMarkLaw p ω
  let New (m : Finset E) := Bad m∨m=∅
  have Hbad (m : Finset E) (hm : 0<p m) : Bad m↔New m := by
    constructor
    · exact Or.inl
    · rintro (H|rfl)
      · exact H
      · exact gain_marks_empty_already_exceptional ed h τ σ p Bad hτ (hσ.trans (by norm_num)) hH hTest hm
  have hC : C∉actualDirtyComponents ed h τ σ New s t := by
    rw [← gain_dirty_bad_congr ed h τ σ Bad New s t (Hbad s hs) (Hbad t ht)]
    exact hClean
  have HQ : Law ed q := gain_normalized_mark_law ed p ω hp hω0
  have HT : SamplingTests ed h q New τ (σ*τ) := gain_normalized_mark_tests ed h τ σ ω p Bad hω0 hTest
  have hD : 0<1+ω := by linarith only [hω0]
  have hq (m : Finset E) (hm : 0<p m) : 0<q m := by
    unfold q gainNormalizedMarkLaw
    exact add_pos_of_pos_of_nonneg (div_pos hm hD) (by split <;> positivity)
  have hMargQ (e : E) : rankFactor (ed e).card*marginal q e≤x e := by
    rw [gain_normalized_mark_marginal,← mul_div_assoc]
    exact (div_le_iff₀ hD).mpr (by simpa [mul_comm] using hMarg e)
  constructor
  · intro HShape
    have H := sampling_actual_B4_eligible_probability ed h x τ σ q New s t C HShape hC
      (hq s hs) (hq t ht) HQ hτ hσ hh hne hFeas hMargQ HT
    have E := gain_normalized_event_upper p ω hp.1 hω0
      (fun u=>actualEligibleThirdMark ed h τ (samplingActualQualified4 ed h τ σ Bad) s t u C)
      (fun u=>actualEligibleThirdMark ed h τ (samplingActualQualified4 ed h τ σ New) s t u C)
      (fun u hu=>(gain_eligible_mark_congr ed h τ _ _ s t u C
        (gain_qualified_bad_congr ed h τ σ Bad New s u (Hbad s hs) (Hbad u hu)).1
        (gain_qualified_bad_congr ed h τ σ Bad New t u (Hbad t ht) (Hbad u hu)).1).mpr)
    change 1/42≤sampleBadMass (gainNormalizedMarkLaw p ω) _ at H
    norm_num at hω
    linarith only [H,E,hω]
  · intro HShape
    have H := sampling_actual_B6_eligible_probability ed h x τ σ q New s t C HShape hC
      (hq s hs) (hq t ht) HQ hτ hσ hh hne hx hxp hi hmin hFeas hMargQ HT
    have E := gain_normalized_event_upper p ω hp.1 hω0
      (fun u=>actualEligibleThirdMark ed h τ (samplingActualQualified6 ed h τ σ Bad) s t u C)
      (fun u=>actualEligibleThirdMark ed h τ (samplingActualQualified6 ed h τ σ New) s t u C)
      (fun u hu=>(gain_eligible_mark_congr ed h τ _ _ s t u C
        (gain_qualified_bad_congr ed h τ σ Bad New s u (Hbad s hs) (Hbad u hu)).2
        (gain_qualified_bad_congr ed h τ σ Bad New t u (Hbad t ht) (Hbad u hu)).2).mpr)
    change 1/3≤sampleBadMass (gainNormalizedMarkLaw p ω) _ at H
    norm_num at hω
    linarith only [H,E,hω]

#print axioms gain_perturbed_real_marks
end
end FKS
