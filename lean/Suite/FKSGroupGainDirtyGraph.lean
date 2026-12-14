import Suite.FKSGroupGainDegreeBound
import Suite.FKSGroupGainDirtyOwnership

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_actual_nbr_nonempty_in_large_component
    (ed : E→Finset V) (s t : Finset E) (C : MatchingLinkComponent ed s t)
    (i : ↥s⊕↥t) (hi : i∈actualComponentVertices ed s t C)
    (h3 : 3≤(actualComponentVertices ed s t C).card) :
    (gainActualNbr ed s t i).Nonempty := by
  classical
  by_contra H
  have H0 (j : ↥s⊕↥t) : ¬matchingLinkAdj ed s t i j :=
    fun H' => H ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H'⟩⟩
  have HS (p q : ↥s⊕↥t) (H : Relation.EqvGen (matchingLinkAdj ed s t) p q) : p=i↔q=i := by
    induction H with
    | rel p q H =>
      constructor <;> intro H'
      · subst p
        exact (H0 q H).elim
      · subst q
        exact (H0 p (matchingLinkAdj_symmetric ed s t H)).elim
    | refl p => exact Iff.rfl
    | symm p q _ H => exact H.symm
    | trans p q r _ _ H H' => exact H.trans H'
  have HC : actualComponentVertices ed s t C⊆{i} := by
    intro e he
    have hEq := ((Finset.mem_filter.mp he).2).trans (Finset.mem_filter.mp hi).2.symm
    exact Finset.mem_singleton.mpr ((HS e i ((linkComponentMk_eq_iff ed s t e i).mp hEq)).mpr rfl)
  have HN := Finset.card_le_card HC
  simp only [Finset.card_singleton] at HN
  omega

theorem gain_actual_large_component_leaf_neighbor
    (ed : E→Finset V) (s t : Finset E) (C : MatchingLinkComponent ed s t)
    (i j : ↥s⊕↥t) (hi : i∈actualComponentVertices ed s t C) (hj : j∈gainActualNbr ed s t i)
    (h3 : 3≤(actualComponentVertices ed s t C).card) (h1 : (gainActualNbr ed s t i).card=1) :
    2≤(gainActualNbr ed s t j).card := by
  have H := (Finset.mem_filter.mp hj).2
  have Hc := (Finset.mem_filter.mp hi).2
  cases i with
  | inl e =>
    cases j with
    | inl j => exact False.elim H
    | inr f =>
      rw [gain_actual_nbr_left_card] at h1
      rw [gain_actual_nbr_right_card]
      have HC := (gain_link_component_large_iff ed s t e f H).mp (Hc.symm ▸ h3)
      omega
  | inr f =>
    cases j with
    | inr j => exact False.elim H
    | inl e =>
      rw [gain_actual_nbr_right_card] at h1
      rw [gain_actual_nbr_left_card]
      have hF := matchingLinkAdj_symmetric ed s t H
      have HE : linkComponentMk ed s t (Sum.inl e)=C := (Quot.sound H).symm.trans Hc
      have H3' : 3≤(actualComponentVertices ed s t (linkComponentMk ed s t (Sum.inl e))).card := by
        rwa [HE]
      have HC := (gain_link_component_large_iff ed s t e f hF).mp H3' 
      omega

/-- The actual dirty graph discharges every ownership geometry
premise; the remaining inputs are the verified per-vertex budget
plus the large-link reserve assigned to its rank-two leaf. -/
theorem gain_actual_dirty_component_margin
    (ed : E→Finset V) (s t : Finset E) (C : MatchingLinkComponent ed s t)
    (penalty : (↥s⊕↥t)→ℝ) (hs : Matching ed s) (ht : Matching ed t)
    (hmin : ∀ e,2≤(ed e).card)
    (h3 : 3≤(actualComponentVertices ed s t C).card)
    (hFee : ∀ e∈actualComponentVertices ed s t C,penalty e≤1)
    (hRankPaid : ∀ e∈actualComponentVertices ed s t C,
      3≤e.elim (fun g : ↥s=>(ed g.1).card) (fun g : ↥t=>(ed g.1).card) → penalty e≤1-1/21)
    (hTwoPaid : ∀ e∈actualComponentVertices ed s t C,
      e.elim (fun g : ↥s=>(ed g.1).card) (fun g : ↥t=>(ed g.1).card)=2 →
      2≤(gainActualNbr ed s t e).card→penalty e≤1-1/21)
    (hReservePaid : ∀ e∈actualComponentVertices ed s t C,∀ f∈gainActualNbr ed s t e,
      e.elim (fun g : ↥s=>(ed g.1).card) (fun g : ↥t=>(ed g.1).card)=2 →
      (gainActualNbr ed s t e).card=1→
      5≤f.elim (fun g : ↥s=>(ed g.1).card) (fun g : ↥t=>(ed g.1).card) → penalty e≤1-1/21) :
    let ν := 2*((actualComponentLinks ed s t C).card:ℝ)-((actualComponentVertices ed s t C).card:ℝ)
    ν/20000-2≤ν-(∑ v∈actualComponentVertices ed s t C,penalty v) := by
  apply gain_dirty_neighbor_grouping _ _ _ _ _ (fun e _ => by cases e <;> exact hmin _)
    (fun e he=>gain_actual_nbr_inside ed s t C e he)
    (fun e he=>gain_actual_nbr_nonempty_in_large_component ed s t C e he h3)
    (fun e he f hf=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,matchingLinkAdj_symmetric ed s t (Finset.mem_filter.mp hf).2⟩)
    ?_ (fun e he f hf h=>gain_actual_large_component_leaf_neighbor ed s t C e f he hf h3 h)
    hFee hRankPaid hTwoPaid hReservePaid ?_
  · intro e he
    cases e with
    | inl e =>
      rw [gain_actual_nbr_left_card]
      exact gain_degree_at_most_rank ed t e.1 ht
    | inr e =>
      rw [gain_actual_nbr_right_card]
      exact gain_degree_at_most_rank ed s e.1 hs
  · rcases actual_component_graph_card_cases ed s t C with H|H
    · exact H.2.le
    · exact H.2.trans (Nat.le_succ _)

#print axioms gain_actual_dirty_component_margin
end
end FKS
