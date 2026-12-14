import Suite.FKSGroupGraphSum
import Suite.FKSGroupGraphSmall

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Degree sum in either orientation of the finite bipartite link graph. -/
theorem componentLinks_card_left_degrees (edges : E → Finset V) (a b : Finset E) :
    (componentLinks edges a b).card = ∑ e ∈ a, (blockers edges b e).card := by
  classical
  apply Nat.cast_injective (R := ℝ)
  rw [componentLinks_card_real,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp [blockers,touchReal,Finset.natCast_card_filter,ite_not]

/-- A size-two side in a tree has one common opposite neighbor. The
count uses the literal tagged graph link cardinal plus side closure,
rather than imposing the unique common neighbor as an extra premise. -/
theorem two_vertex_tree_common_neighbor
    (edges : E → Finset V) (s t : Finset E) (h : E → ℝ)
    (C : MatchingLinkComponent edges s t) (e f : E) (hne : e ≠ f)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (hleft : leftMatchingComponent edges s t C = {e,f})
    (htree : (actualComponentLinks edges s t C).card = (rightMatchingComponent edges s t C).card+1) :
    ∃ g, blockers edges t e ∩ blockers edges t f = {g} := by
  classical
  let b := rightMatchingComponent edges s t C
  let be := blockers edges t e
  let bf := blockers edges t f
  have H := (matchingComponent_blocker_unions edges s t C hedge h hh hs ht).1
  rw [hleft,Finset.biUnion_insert,Finset.singleton_biUnion] at H
  have Hb : be ∪ bf = b := H
  have Hsub : b ⊆ t := (matchingComponent_closures edges s t C).2.1
  have Hbe : be ⊆ b := fun q hq => Hb ▸ Finset.mem_union_left bf hq
  have Hbf : bf ⊆ b := fun q hq => Hb ▸ Finset.mem_union_right be hq
  have HbEq {p : E} (Hp : blockers edges t p ⊆ b) : blockers edges b p = blockers edges t p := by
    ext j
    simp only [blockers,Finset.mem_filter]
    constructor
    · rintro ⟨hjb,hd⟩
      exact ⟨Hsub hjb,hd⟩
    · rintro ⟨hjt,hd⟩
      exact ⟨Hp (Finset.mem_filter.mpr ⟨hjt,hd⟩),hd⟩
  have Hcards := actualComponentLinks_card edges s t C
  rw [hleft,componentLinks_card_left_degrees,Finset.sum_insert (by simpa using hne),
    Finset.sum_singleton,HbEq Hbe,HbEq Hbf,htree] at Hcards
  have HI := Finset.card_union_add_card_inter be bf
  rw [Hb] at HI
  have H1 : (be ∩ bf).card = 1 := by
    change b.card+1 = be.card+bf.card at Hcards
    omega
  exact Finset.card_eq_one.mp H1

#print axioms componentLinks_card_left_degrees
#print axioms two_vertex_tree_common_neighbor
end
end FKS
