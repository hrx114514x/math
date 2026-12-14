import Suite.FKSSamplingCleanComponents
import Suite.FKSSamplingOpeningStar
import Suite.FKSSamplingOpeningPathMass
import Suite.FKSSamplingMarkedLossGap

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingPivotComponent (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s t : Finset E) (f : E) (hf : f∈priceHigh h τ s) :
    MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t) :=
  linkComponentMk ed (priceHigh h τ s) (priceHigh h τ t) (Sum.inl ⟨f,hf⟩)

def samplingPivotOpposite (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s t : Finset E) (f : E) (hf : f∈priceHigh h τ s) : Finset E :=
  rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) (samplingPivotComponent ed h τ s t f hf)

def samplingStarSameRank (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ) (P : Finset E→ℝ)
    (Bad : Finset E→Prop) (s : Finset E) (f : E) (hf : f∈priceHigh h τ s) (u : Finset E) : Prop :=
  0<P u ∧ samplingPivotComponent ed h τ s u f hf∉actualDirtyComponents ed h τ σ Bad s u ∧
    ∃ g,samplingPivotOpposite ed h τ s u f hf={g} ∧
      (ed g).card=(ed f).card ∧ (ed f∩ed g).Nonempty

def samplingStarThreeLeaves (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ) (P : Finset E→ℝ)
    (Bad : Finset E→Prop) (s : Finset E) (f : E) (hf : f∈priceHigh h τ s) (u : Finset E) : Prop :=
  0<P u ∧ samplingPivotComponent ed h τ s u f hf∉actualDirtyComponents ed h τ σ Bad s u ∧
    (samplingPivotOpposite ed h τ s u f hf).card=3 ∧
    ∀ g∈samplingPivotOpposite ed h τ s u f hf,(ed g).card=2 ∧ (ed f∩ed g).Nonempty

theorem sampling_pivot_in_own_component (ed : E→Finset V) (h : E→ℝ) (τ : ℝ)
    (s u : Finset E) (f : E) (hf : f∈priceHigh h τ s) :
    f∈leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ u)
      (samplingPivotComponent ed h τ s u f hf) :=
  (mem_leftMatchingComponent _ _ _ _ _).mpr ⟨hf,rfl⟩

/-- The two non-marking shapes of the actual component at an old B4
center have combined probability at most 41/42. Coverage of every
old leaf is derived from listed moves, not put into the new events. -/
theorem actual_open_star_bad_offer_probability (ed : E→Finset V) (h x : E→ℝ) (τ σ : ℝ)
    (P : Finset E→ℝ) (Bad : Finset E→Prop) (s : Finset E) (f e : E)
    (hf : f∈priceHigh h τ s) (he : τ≤h e) (hRank : (ed f).card=3∨(ed f).card=4)
    (hLeaf : (ed e).card=2) (hOld : blockers ed (priceHigh h τ s) e={f})
    (hOldLow : lowInterference ed h τ s e≤σ*τ)
    (hτ : 0<τ) (hσ : σ<1/5) (hs : 0<P s)
    (hh : ∀ j,0≤h j) (hne : ∀ j,(ed j).Nonempty) (hp : ∀ u,0≤P u) (hP : (∑ u,P u)=1)
    (hx : Feasible ed x) (hMarg : ∀ j,rankFactor (ed j).card*marginal P j≤x j)
    (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    1/42 ≤ sampleBadMass P (fun u=>
      ¬(samplingStarSameRank ed h τ σ P Bad s f hf u∨samplingStarThreeLeaves ed h τ σ P Bad s f hf u)) := by
  classical
  let A := samplingStarSameRank ed h τ σ P Bad s f hf
  let B := samplingStarThreeLeaves ed h τ σ P Bad s f hf
  let R := samplingPivotOpposite ed h τ s
  have hDis (u : Finset E) (ha : A u) : ¬B u := by
    rintro ⟨_,_,hB,_⟩
    obtain ⟨_,_,g,hA,_,_⟩ := ha
    rw [hA,Finset.card_singleton] at hB
    omega
  have hSub (u : Finset E) : samplingPivotOpposite ed h τ s u f hf⊆u :=
    (matchingComponent_closures ed (priceHigh h τ s) (priceHigh h τ u)
      (samplingPivotComponent ed h τ s u f hf)).2.1.trans (Finset.filter_subset _ _)
  have hCover (u : Finset E) (hu : 0<P u)
      (hClean : samplingPivotComponent ed h τ s u f hf∉actualDirtyComponents ed h τ σ Bad s u) :
      ∃ g∈samplingPivotOpposite ed h τ s u f hf,(ed e∩ed g).Nonempty := by
    obtain ⟨g,hG,hD⟩ := actual_clean_flip_forces_unique_high_client ed h τ σ P Bad s u
      (samplingPivotComponent ed h τ s u f hf) e f hh hne hτ hσ hs hu hClean hTest he
      (sampling_pivot_in_own_component ed h τ s u f hf) hOld hOldLow
    exact ⟨g,hG,Finset.not_disjoint_iff_nonempty_inter.mp (fun HD=>hD HD.symm)⟩
  have hA (u : Finset E) (ha : A u) :
      ∃ j∈u,(ed j).card=(ed f).card ∧ (ed f∩ed j).Nonempty ∧ (ed e∩ed j).Nonempty := by
    obtain ⟨hp,hC,g,hg,hRk,hMeet⟩ := ha
    obtain ⟨j,hJ,hCover'⟩ := hCover u hp hC
    rw [hg,Finset.mem_singleton] at hJ
    subst j
    exact ⟨g,hSub u (hg.symm ▸ Finset.mem_singleton_self g),hRk,hMeet,hCover'⟩
  have hB (u : Finset E) (hb : B u) :
      ∃ T⊆u,T.card=3 ∧ (∀ j∈T,(ed j).card=2 ∧ (ed f∩ed j).Nonempty) ∧
        ∃ j∈u,(ed j).card=2 ∧ (ed e∩ed j).Nonempty := by
    obtain ⟨hp,hC,hCard,hAll⟩ := hb
    obtain ⟨j,hJ,hCover'⟩ := hCover u hp hC
    exact ⟨_,hSub u,hCard,hAll,j,hSub u hJ,(hAll j hJ).1,hCover'⟩
  have H := opening_star_probability_bound ed x P (ed f) (ed e) (ed f).card hRank rfl hLeaf hx
    hMarg hp hne A B hDis hA hB
  have hMass : samplingEventMass P A+samplingEventMass P B+
      sampleBadMass P (fun u=>¬(A u∨B u))=1 := by
    unfold samplingEventMass sampleBadMass
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← hP]
    apply Finset.sum_congr rfl
    intro u _
    by_cases ha : A u
    · simp [ha,hDis u ha]
    · by_cases hb : B u <;> simp [ha,hb]
  change 1/42≤sampleBadMass P (fun u=>¬(A u∨B u))
  linarith only [H,hMass]

#print axioms actual_open_star_bad_offer_probability
end
end FKS
