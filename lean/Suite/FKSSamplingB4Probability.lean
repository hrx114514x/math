import Suite.FKSSamplingB4Offer

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1650000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sampled_dirty_component_swap (ed : E→Finset V) (h : E→ℝ) (τ σ : ℝ)
    (Bad : Finset E→Prop) (s t : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t)) :
    C∈actualDirtyComponents ed h τ σ Bad s t ↔
    swappedSamplingComponent ed (priceHigh h τ s) (priceHigh h τ t) C∈
      actualDirtyComponents ed h τ σ Bad t s := by
  classical
  unfold actualDirtyComponents
  simp only [Finset.mem_filter,every_actual_component_is_listed,true_and,
    sampling_component_interference_sides,swapped_sampling_component_left,
    swapped_sampling_component_right]
  rw [add_comm (∑ u∈leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C,
    lowInterference ed h τ t u),or_left_comm]

/-- An actual old clean left-centered B4 contributes a true available
mark on its old center with probability at least 1/42. No star coverage
or slot-count premise for the replacement pair remains. -/
theorem actual_clean_B4_left_mark_probability (ed : E→Finset V) (h x : E→ℝ) (τ σ : ℝ)
    (P : Finset E→ℝ) (Bad : Finset E→Prop) (s t : Finset E)
    (C : MatchingLinkComponent ed (priceHigh h τ s) (priceHigh h τ t))
    (f : E) (hF : leftMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C={f})
    (h3 : (rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C).card=3)
    (hLeaves : ∀ j∈rightMatchingComponent ed (priceHigh h τ s) (priceHigh h τ t) C,
      (ed j).card=2 ∧ (ed f∩ed j).Nonempty)
    (hRank : (ed f).card=3∨(ed f).card=4)
    (hClean : C∉actualDirtyComponents ed h τ σ Bad s t)
    (hS : 0<P s) (hT : 0<P t) (hP : Law ed P)
    (hτ : 0<τ) (hσ : σ<1/5) (hh : ∀ i,0≤h i) (hne : ∀ i,(ed i).Nonempty)
    (hx : Feasible ed x) (hMarg : ∀ j,rankFactor (ed j).card*marginal P j≤x j)
    (hTest : SamplingTests ed h P Bad τ (σ*τ)) :
    ∃ hf : f∈priceHigh h τ s,
      1/42≤sampleBadMass P (fun u=>SamplingB4NewMarkClass ed h τ σ Bad s u
        (samplingPivotComponent ed h τ s u f hf)) := by
  classical
  let a := priceHigh h τ s
  let b := priceHigh h τ t
  let L := leftMatchingComponent ed a b C
  let R := rightMatchingComponent ed a b C
  obtain ⟨hLA,hRB,_,hCL⟩ := matchingComponent_closures ed a b C
  have hF' : L={f} := hF
  have hfL : f∈L := by rw [hF']; exact Finset.mem_singleton_self f
  let hf : f∈a := hLA hfL
  refine ⟨hf,?_⟩
  have hRMatch : Matching ed R := fun e he j hj H=>
    hP.2.2 t hT e (Finset.mem_filter.mp (hRB he)).1 j (Finset.mem_filter.mp (hRB hj)).1 H
  have h3' : R.card=3 := h3
  have hRpos : R.Nonempty := Finset.card_pos.mp (by omega : 0<R.card)
  obtain ⟨e,he⟩ := hRpos
  have H := (clean_actual_component_conditions ed h τ σ P Bad s t C hS hT hClean hTest).1
  have hOld (j : E) (hj : j∈R) : τ≤h j ∧ blockers ed a j={f} ∧ lowInterference ed h τ s j≤σ*τ := by
    refine ⟨(Finset.mem_filter.mp (hRB hj)).2,?_,?_⟩
    · apply Finset.Subset.antisymm
      · intro q hq
        have HE := hCL (Finset.mem_biUnion.mpr ⟨j,hj,hq⟩)
        change q∈L at HE
        rwa [hF'] at HE
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
          ⟨hf,Finset.not_disjoint_iff_nonempty_inter.mpr (by
            simpa only [Finset.inter_comm] using (hLeaves j hj).2)⟩)
    · have H₁ := Finset.single_le_sum (f:=lowInterference ed h τ s)
        (fun _ _=>Finset.sum_nonneg (fun i _=>hh i)) hj
      have H₂ : 0≤∑ i∈L,lowInterference ed h τ t i :=
        Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun i _=>hh i))
      linarith only [H₁,H₂,H]
  have Hprob := actual_open_star_bad_offer_probability ed h x τ σ P Bad s f e hf
    (hOld e he).1 hRank (hLeaves e he).1 (hOld e he).2.1 (hOld e he).2.2
    hτ hσ hS hh hne hP.1 hP.2.1 hx hMarg hTest
  apply Hprob.trans
  unfold sampleBadMass
  apply Finset.sum_le_sum
  intro u _
  split_ifs with HC HM
  · exact le_rfl
  · by_cases hu : 0<P u
    · exact (HM (B4_structural_complement_markable ed h τ σ P Bad s u f hf hRank R hRMatch h3
        hOld hS hu hτ hσ hh hne hTest HC)).elim
    · rw [le_antisymm (le_of_not_gt hu) (hP.1 u)]
  · exact hP.1 u
  · exact le_rfl

#print axioms sampled_dirty_component_swap
#print axioms actual_clean_B4_left_mark_probability
end
end FKS
