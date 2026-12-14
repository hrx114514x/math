import Suite.FKSGroupGainDegreeBound

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sampling_closed_tag_set_constant_on_component (ed : E → Finset V) (a b : Finset E)
    (W : Finset (↥a ⊕ ↥b))
    (H : ∀ v∈W,∀ w,matchingLinkAdj ed a b v w  →  w∈W)
    (v w : ↥a ⊕ ↥b) (he : linkComponentMk ed a b v=linkComponentMk ed a b w) :
    v∈W↔w∈W := by
  let f : MatchingLinkComponent ed a b → Prop :=
    Quot.lift (fun v=>v∈W) (by
      intro j k hk
      exact propext ⟨fun HJ=>H j HJ k hk,
        fun HK=>H k HK j (matchingLinkAdj_symmetric ed a b hk)⟩)
  exact Iff.of_eq (congrArg f he)

theorem sampling_two_known_neighbors_are_all (ed : E → Finset V) (a b : Finset E)
    (v w₁ w₂ : ↥a ⊕ ↥b) (H : (gainActualNbr ed a b v).card ≤ 2)
    (hNe : w₁≠w₂) (h₁ : matchingLinkAdj ed a b v w₁) (h₂ : matchingLinkAdj ed a b v w₂) :
    gainActualNbr ed a b v={w₁,w₂} := by
  classical
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩
  · rwa [Finset.card_pair hNe]

/-- A true four-cycle whose four vertices have degree at most two is
its entire component, so a six-vertex component cannot contain one. -/
theorem sampling_b6_no_four_cycle (ed : E → Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (v₀ v₁ : ↥a) (w₀ w₁ : ↥b)
    (hV : v₀≠v₁) (hW : w₀≠w₁)
    (hC : linkComponentMk ed a b (.inl v₀)=C)
    (hSize : 4<(actualComponentVertices ed a b C).card)
    (hDegree : ∀ u : ↥a ⊕ ↥b,linkComponentMk ed a b u=C  →  (gainActualNbr ed a b u).card ≤ 2) :
    ¬(matchingLinkAdj ed a b (.inl v₀) (.inr w₀) ∧
      matchingLinkAdj ed a b (.inl v₀) (.inr w₁) ∧
      matchingLinkAdj ed a b (.inl v₁) (.inr w₀) ∧
      matchingLinkAdj ed a b (.inl v₁) (.inr w₁)) := by
  classical
  rintro ⟨h00,h01,h10,h11⟩
  let W : Finset (↥a ⊕ ↥b) := {Sum.inl v₀,Sum.inl v₁,Sum.inr w₀,Sum.inr w₁}
  have W0 : (Sum.inl v₀ : ↥a ⊕ ↥b)∈W := by simp [W]
  have Cw0 : linkComponentMk ed a b (.inr w₀)=C := (Quot.sound h00).symm.trans hC
  have Cw1 : linkComponentMk ed a b (.inr w₁)=C := (Quot.sound h01).symm.trans hC
  have Cv1 : linkComponentMk ed a b (.inl v₁)=C := (Quot.sound h10).trans Cw0
  have neqV : (Sum.inl v₀ : ↥a ⊕ ↥b)≠Sum.inl v₁ := fun H=>hV (Sum.inl.inj H)
  have neqW : (Sum.inr w₀ : ↥a ⊕ ↥b)≠Sum.inr w₁ := fun H=>hW (Sum.inr.inj H)
  have hClosure (j : ↥a ⊕ ↥b) (hj : j∈W) (k : ↥a ⊕ ↥b)
      (H : matchingLinkAdj ed a b j k) : k∈W := by
    have hk : k∈gainActualNbr ed a b j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · rw [sampling_two_known_neighbors_are_all ed a b _ _ _ (hDegree _ hC) neqW h00 h01] at hk
      exact (show {Sum.inr w₀,Sum.inr w₁}⊆W by simp [W,Finset.insert_subset_iff]) hk
    · rw [sampling_two_known_neighbors_are_all ed a b _ _ _ (hDegree _ Cv1) neqW h10 h11] at hk
      exact (show {Sum.inr w₀,Sum.inr w₁}⊆W by simp [W,Finset.insert_subset_iff]) hk
    · rw [sampling_two_known_neighbors_are_all ed a b _ _ _ (hDegree _ Cw0) neqV
        (matchingLinkAdj_symmetric ed a b h00) (matchingLinkAdj_symmetric ed a b h10)] at hk
      exact (show {Sum.inl v₀,Sum.inl v₁}⊆W by simp [W,Finset.insert_subset_iff]) hk
    · rw [sampling_two_known_neighbors_are_all ed a b _ _ _ (hDegree _ Cw1) neqV
        (matchingLinkAdj_symmetric ed a b h01) (matchingLinkAdj_symmetric ed a b h11)] at hk
      exact (show {Sum.inl v₀,Sum.inl v₁}⊆W by simp [W,Finset.insert_subset_iff]) hk
  have hSub : actualComponentVertices ed a b C⊆W := by
    intro w hw
    have H := (Finset.mem_filter.mp hw).2
    exact (sampling_closed_tag_set_constant_on_component ed a b W hClosure _ _ (hC.trans H.symm)).mp W0
  have HW := Finset.card_le_card hSub
  have Hfour : W.card ≤ 4 := by
    calc
      W.card  ≤  ({Sum.inl v₁,Sum.inr w₀,Sum.inr w₁} : Finset (↥a ⊕ ↥b)).card+1 := Finset.card_insert_le _ _
      _  ≤  (({Sum.inr w₀,Sum.inr w₁} : Finset (↥a ⊕ ↥b)).card+1)+1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _  ≤  4 := by simp [Finset.card_pair neqW]
  omega

#print axioms sampling_b6_no_four_cycle
end
end FKS
