import Suite.FKSSamplingActualMoveList
import Suite.FKSSamplingOpeningPathFlip

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1150000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def swappedSamplingComponent (ed : E→Finset V) (a b : Finset E) :
    MatchingLinkComponent ed a b → MatchingLinkComponent ed b a :=
  Quot.lift (fun x : ↥a ⊕ ↥b => linkComponentMk ed b a x.swap) (by
    intro x y H
    apply Quot.sound
    cases x <;> cases y <;> simpa only [Sum.swap,matchingLinkAdj,Finset.inter_comm] using H)

theorem swapped_sampling_component_involution (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) :
    swappedSamplingComponent ed b a (swappedSamplingComponent ed a b C)=C := by
  induction C using Quot.inductionOn with
  | _ u => cases u <;> rfl

theorem swapped_sampling_component_left (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) :
    leftMatchingComponent ed b a (swappedSamplingComponent ed a b C)=rightMatchingComponent ed a b C := by
  ext e
  rw [mem_leftMatchingComponent,mem_rightMatchingComponent]
  constructor
  · rintro ⟨he,hE⟩
    refine ⟨he,?_⟩
    have H := congrArg (swappedSamplingComponent ed b a) hE
    rw [swapped_sampling_component_involution] at H
    exact H
  · rintro ⟨he,hE⟩
    exact ⟨he,congrArg (swappedSamplingComponent ed a b) hE⟩

theorem swapped_sampling_component_right (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) :
    rightMatchingComponent ed b a (swappedSamplingComponent ed a b C)=leftMatchingComponent ed a b C := by
  have H := swapped_sampling_component_left ed b a (swappedSamplingComponent ed a b C)
  rw [swapped_sampling_component_involution] at H
  exact H.symm

theorem every_actual_component_is_listed (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) : C∈listedMatchingComponents ed a b := by
  classical
  induction C using Quot.inductionOn with
  | _ u => exact Finset.mem_image_of_mem (linkComponentMk ed a b) (Finset.mem_univ u)

theorem sampling_component_interference_sides (ed : E→Finset V) (h : E→ℝ)
    (τ : ℝ) (s t : Finset E) (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t)) :
    pollingComponentInterference ed h τ s t C=
      (∑ u∈rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C,lowInterference ed h τ s u)+
      (∑ v∈leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C,lowInterference ed h τ t v) := by
  classical
  let a := priceHigh h τ s
  let b := priceHigh h τ t
  unfold pollingComponentInterference actualComponentVertices
  rw [Finset.sum_filter,Fintype.sum_sum_type]
  let L (e : ↥a) := linkComponentMk ed a b (.inl e)=C
  let R (e : ↥b) := linkComponentMk ed a b (.inr e)=C
  change (∑ e : ↥a,if L e then lowInterference ed h τ t e.val else 0)+
    (∑ e : ↥b,if R e then lowInterference ed h τ s e.val else 0)=_
  rw [← Finset.sum_filter,← Finset.sum_filter,add_comm]
  congr 1
  · unfold rightMatchingComponent
    rw [Finset.sum_image]
    · rfl
    · intro x _ y _ H
      exact Subtype.ext H
  · unfold leftMatchingComponent
    rw [Finset.sum_image]
    · rfl
    · intro x _ y _ H
      exact Subtype.ext H

theorem clean_actual_component_conditions (ed : E→Finset V) (h : E→ℝ)
    (τ σ : ℝ) (P : Finset E→ℝ) (Bad : Finset E→Prop) (s t : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t))
    (hs : 0<P s) (ht : 0<P t) (hClean : C∉actualDirtyComponents ed h τ σ Bad s t)
    (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    let A := leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
    let B := rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C
    (∑ u∈B,lowInterference ed h τ s u)+(∑ v∈A,lowInterference ed h τ t v)≤σ*τ ∧
    samplingPrice h (samplingFlip ed h τ s A B)≤samplingPrice h s+σ*τ ∧
    samplingPrice h (samplingFlip ed h τ t B A)≤samplingPrice h t+σ*τ ∧
    ∀ e,τ≤h e→samplingPrice h (insertionMove ed (samplingFlip ed h τ s A B) {e})
      ≤samplingPrice h s+σ*τ := by
  classical
  intro A B
  let a := priceHigh h τ s
  let b := priceHigh h τ t
  have hC := every_actual_component_is_listed ed a b C
  have hN : ¬(Bad s∨Bad t∨σ*τ<pollingComponentInterference ed h τ s t C) :=
    fun H=>hClean (Finset.mem_filter.mpr ⟨hC,H⟩)
  push_neg at hN
  have hRev := every_actual_component_is_listed ed b a (swappedSamplingComponent ed a b C)
  refine ⟨?_,hTest.flip s t hs ht hN.1 hN.2.1 C hC,?_,?_⟩
  · exact (sampling_component_interference_sides ed h τ s t C) ▸ hN.2.2
  · have H := hTest.flip t s ht hs hN.2.1 hN.1 _ hRev
    unfold samplingComponentFlip at H
    rw [swapped_sampling_component_left,swapped_sampling_component_right] at H
    exact H
  · exact hTest.flipInsert s t hs ht hN.1 hN.2.1 C hC

theorem actual_clean_flip_forces_unique_high_client (ed : E→Finset V) (h : E→ℝ)
    (τ σ : ℝ) (P : Finset E→ℝ) (Bad : Finset E→Prop) (s t : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t)) (e f : E)
    (hh : ∀ j,0≤h j) (hne : ∀ j,(ed j).Nonempty) (hτ : 0<τ) (hσ : σ<1/5)
    (hs : 0<P s) (ht : 0<P t) (hClean : C∉actualDirtyComponents ed h τ σ Bad s t)
    (hTest : SamplingTests ed h P Bad τ (σ*τ)) (hE : τ≤h e)
    (hf : f∈leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C)
    (hB : blockers ed (priceHigh h τ s) e={f}) (hLow : lowInterference ed h τ s e≤σ*τ) :
    ∃ g∈rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C,¬Disjoint (ed g) (ed e) := by
  obtain ⟨hL,hR,hB₁,hB₂⟩ := matchingComponent_closures ed (priceHigh h τ s) (priceHigh h τ t) C
  obtain ⟨hT₁,hT₂,hT₃,hT₄⟩ := clean_actual_component_conditions ed h τ σ P Bad s t C hs ht hClean hTest
  exact opening_path_flip_covers ed h τ σ s t _ _ e f hne hh hτ hσ hE hL hR hB₂ hB₁
    hT₁ hT₂ hT₃ (hT₄ e hE) hf hB hLow

#print axioms sampling_component_interference_sides
#print axioms actual_clean_flip_forces_unique_high_client
end
end FKS
