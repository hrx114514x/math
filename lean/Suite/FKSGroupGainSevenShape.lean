import Suite.FKSGroupGainAllTwoActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_seven_all_two_side_sizes (ed : E → Finset V) (a b : Finset E)
    (ha : Matching ed a) (hb : Matching ed b)
    (hV : a.card+b.card=7) (hL : (componentLinks ed a b).card=6)
    (ha2 : ∀ e∈a,(ed e).card=2) (hb2 : ∀ e∈b,(ed e).card=2) :
    a.card≤4 ∧ b.card≤4 := by
  obtain ⟨hU,hW⟩ : (a.biUnion ed).card=2*a.card ∧ (b.biUnion ed).card=2*b.card := by
    constructor
    · rw [Finset.card_biUnion (fun e he f hf hne=>ha e he f hf hne)]
      rw [Finset.sum_congr rfl ha2]
      simp [Nat.mul_comm]
    · rw [Finset.card_biUnion (fun e he f hf hne=>hb e he f hf hne)]
      rw [Finset.sum_congr rfl hb2]
      simp [Nat.mul_comm]
  have h := linked_matching_ground_limit ed a b ha hb
  have HU := Finset.card_le_card (Finset.subset_union_left : a.biUnion ed ⊆ a.biUnion ed ∪ b.biUnion ed)
  have HW := Finset.card_le_card (Finset.subset_union_right : b.biUnion ed ⊆ a.biUnion ed ∪ b.biUnion ed)
  rw [← Finset.card_biUnion (fun e he f hf hne=>ha e he f hf hne),
    ← Finset.card_biUnion (fun e he f hf hne=>hb e he f hf hne),hU,hW,hL] at h
  rw [hU] at HU
  rw [hW] at HW
  omega

#print axioms gain_seven_all_two_side_sizes
end
end FKS
