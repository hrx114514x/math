import Suite.FKSSamplingMarkExistentialTransfer
import Suite.FKSSamplingComponentMarkStats
import Suite.FKSSamplingB4Probability
import Suite.FKSSamplingB6ActualProbability
import Suite.FKSSamplingMarkLedgerLocal

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingActualQualified4 (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ) (Bad : Finset E → Prop)
    (s u : Finset E) : Finset (highComponentType ed h τ s u) :=
  let a := priceHigh h τ s
  let b := priceHigh h τ u
  (listedMatchingComponents ed a b).filter (fun C=>
    samplingLedgerAccept4 ((actualComponentVertices ed a b C).card:ℝ)
      (C∈actualDirtyComponents ed h τ σ Bad s u) (SamplingB4StructuralShape ed a b C)
      (SamplingB6PossibleZeroShape ed h a b C) (SamplingJSingle ed a b C))

def samplingActualQualified6 (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ) (Bad : Finset E → Prop)
    (s u : Finset E) : Finset (highComponentType ed h τ s u) :=
  let a := priceHigh h τ s
  let b := priceHigh h τ u
  (listedMatchingComponents ed a b).filter (fun C=>
    samplingLedgerAccept6 ((actualComponentVertices ed a b C).card:ℝ)
      (C∈actualDirtyComponents ed h τ σ Bad s u) (SamplingB6PossibleZeroShape ed h a b C))

theorem sampling_actual_B4_class_qualifies (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ) (Bad : Finset E → Prop)
    (s u : Finset E) (C : highComponentType ed h τ s u)
    (H : SamplingB4NewMarkClass ed h τ σ Bad s u C) :
    C∈samplingActualQualified4 ed h τ σ Bad s u := by
  classical
  let a := priceHigh h τ s
  let b := priceHigh h τ u
  refine Finset.mem_filter.mpr ⟨every_actual_component_is_listed ed a b C,?_⟩
  rcases H with H|H|⟨H,Hstar,f,hf,hRank⟩
  · exact Or.inl H
  · exact Or.inr (Or.inl H)
  · refine Or.inr (Or.inr ⟨by exact_mod_cast H,Hstar,fun Hpath=>?_⟩)
    obtain ⟨hfA,hFC⟩ := (mem_leftMatchingComponent ed a b C f).mp hf
    have h := Hpath.2.2.2.1 (Sum.inl ⟨f,hfA⟩) hFC
    change (ed f).card=2 at h
    omega

theorem sampling_actual_B6_class_qualifies (ed : E → Finset V) (h : E → ℝ) (τ σ : ℝ) (Bad : Finset E → Prop)
    (s u : Finset E) (C : highComponentType ed h τ s u)
    (H : SamplingB6NewMarkClass ed h τ σ Bad s u C) :
    C∈samplingActualQualified6 ed h τ σ Bad s u := by
  classical
  refine Finset.mem_filter.mpr ⟨every_actual_component_is_listed ed _ _ C,?_⟩
  rcases H with H|⟨H,Hshape⟩
  · exact Or.inl H
  · exact Or.inr ⟨by exact_mod_cast H,Hshape⟩

theorem sample_bad_mass_monotone {P Q : Finset E → Prop} (p : Finset E → ℝ) (hp : ∀ u,0 ≤ p u)
    (h : ∀ u,P u → Q u) : sampleBadMass p P ≤ sampleBadMass p Q := by
  unfold sampleBadMass
  apply Finset.sum_le_sum
  intro u _
  split_ifs with hP hQ
  · exact le_rfl
  · exact (hQ (h u hP)).elim
  · exact hp u
  · exact le_rfl

theorem sampling_actual_B4_eligible_probability (ed : E → Finset V) (h x : E → ℝ) (τ σ : ℝ)
    (P : Finset E → ℝ) (Bad : Finset E → Prop) (s t : Finset E)
    (C : highComponentType ed h τ s t)
    (hShape : SamplingB4StructuralShape ed (priceHigh h τ s) (priceHigh h τ t) C)
    (hClean : C∉actualDirtyComponents ed h τ σ Bad s t)
    (hS : 0<P s) (hT : 0<P t) (hP : Law ed P)
    (hτ : 0<τ) (hσ : σ<1/5) (hh : ∀ i,0 ≤ h i) (hne : ∀ i,(ed i).Nonempty)
    (hx : Feasible ed x) (hMarg : ∀ j,rankFactor (ed j).card*marginal P j ≤ x j)
    (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    1/42 ≤ sampleBadMass P (fun u=>actualEligibleThirdMark ed h τ (samplingActualQualified4 ed h τ σ Bad) s t u C) := by
  classical
  let a := priceHigh h τ s
  let b := priceHigh h τ t
  rcases hShape with ⟨f,hF,hRank,h3,hLeaves⟩|⟨f,hF,hRank,h3,hLeaves⟩
  · obtain ⟨hf,H⟩ := actual_clean_B4_left_mark_probability ed h x τ σ P Bad s t C f hF h3
      hLeaves hRank hClean hS hT hP hτ hσ hh hne hx hMarg hTest
    apply H.trans (sample_bad_mass_monotone P hP.1 _)
    intro u HU
    have hMem : f∈leftMatchingComponent ed a b C := by rw [hF]; exact Finset.mem_singleton_self _
    apply actual_eligible_third_mark_left ed h τ (samplingActualQualified4 ed h τ σ Bad) s t u C f hf hMem
    exact sampling_actual_B4_class_qualifies ed h τ σ Bad s u _ HU
  · let C' := swappedSamplingComponent ed a b C
    have hL : leftMatchingComponent ed b a C'={f} :=
      (swapped_sampling_component_left ed a b C).trans hF
    have hR : (rightMatchingComponent ed b a C').card=3 := by
      rw [swapped_sampling_component_right ed a b C]
      exact h3
    have hLeaves' : ∀ j∈rightMatchingComponent ed b a C', (ed j).card=2∧(ed f∩ed j).Nonempty := by
      rw [swapped_sampling_component_right ed a b C]
      exact hLeaves
    have hClean' : C'∉actualDirtyComponents ed h τ σ Bad t s :=
      fun H=>hClean ((sampled_dirty_component_swap ed h τ σ Bad s t C).mpr H)
    obtain ⟨hf,H⟩ := actual_clean_B4_left_mark_probability ed h x τ σ P Bad t s C' f hL hR
      hLeaves' hRank hClean' hT hS hP hτ hσ hh hne hx hMarg hTest
    apply H.trans (sample_bad_mass_monotone P hP.1 _)
    intro u HU
    have hMem : f∈rightMatchingComponent ed a b C := by rw [hF]; exact Finset.mem_singleton_self _
    apply actual_eligible_third_mark_right ed h τ (samplingActualQualified4 ed h τ σ Bad) s t u C f hf hMem
    exact sampling_actual_B4_class_qualifies ed h τ σ Bad t u _ HU

theorem sampling_actual_B6_eligible_probability (ed : E → Finset V) (h x : E → ℝ) (τ σ : ℝ)
    (P : Finset E → ℝ) (Bad : Finset E → Prop) (s t : Finset E)
    (C : highComponentType ed h τ s t)
    (hShape : SamplingB6PossibleZeroShape ed h (priceHigh h τ s) (priceHigh h τ t) C)
    (hClean : C∉actualDirtyComponents ed h τ σ Bad s t)
    (hS : 0<P s) (hT : 0<P t) (hP : Law ed P)
    (hτ : 0<τ) (hσ : σ<1/5) (hh : ∀ i,0 ≤ h i) (hne : ∀ i,(ed i).Nonempty)
    (hx : x∈({x | Feasible ed x} : Set (E → ℝ)).extremePoints ℝ) (hxp : ∀ e,0<x e)
    (hInj : Function.Injective ed) (hRanks : ∀ e,2 ≤ (ed e).card)
    (hFeas : Feasible ed x) (hMarg : ∀ j,rankFactor (ed j).card*marginal P j ≤ x j)
    (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    1/3 ≤ sampleBadMass P (fun u=>actualEligibleThirdMark ed h τ (samplingActualQualified6 ed h τ σ Bad) s t u C) := by
  obtain ⟨eL,eR,hL,hR,hMemL,hMemR,HP⟩ := actual_clean_B6_mark_probability ed x hx hxp hInj
    h τ σ P Bad s t C hShape hClean hS hT hP hRanks hFeas hMarg hh hne hτ hσ hTest
  apply HP.trans (sample_bad_mass_monotone P hP.1 _)
  intro u HU
  rcases HU with HU|HU
  · exact actual_eligible_third_mark_right ed h τ (samplingActualQualified6 ed h τ σ Bad) s t u C eR hR hMemR
      (sampling_actual_B6_class_qualifies ed h τ σ Bad t u _ HU)
  · exact actual_eligible_third_mark_left ed h τ (samplingActualQualified6 ed h τ σ Bad) s t u C eL hL hMemL
      (sampling_actual_B6_class_qualifies ed h τ σ Bad s u _ HU)

#print axioms sampling_actual_B4_eligible_probability
#print axioms sampling_actual_B6_eligible_probability
end
end FKS
