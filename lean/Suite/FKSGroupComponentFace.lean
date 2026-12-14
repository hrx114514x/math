import Suite.FKSGroupGraphSides
import Suite.FKSGroupGraphCard

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The two exact finite interfaces of a matched component. It is
symmetric without building a second quotient for the reversed orientation. -/
structure ComponentFace (edges : E → Finset V) (h : E → ℝ) (s t a b : Finset E) : Prop where
  left_subset : a ⊆ s
  right_subset : b ⊆ t
  left_union : a.biUnion (blockers edges t) = b
  right_union : b.biUnion (blockers edges s) = a
  balance : (∑ e ∈ a,h e) = ∑ e ∈ b,h e

theorem ComponentFace.symm {edges : E → Finset V} {h : E → ℝ} {s t a b : Finset E}
    (F : ComponentFace edges h s t a b) : ComponentFace edges h t s b a :=
  ⟨F.right_subset,F.left_subset,F.right_union,F.left_union,F.balance.symm⟩

theorem actual_component_face (edges : E → Finset V) (h : E → ℝ) (s t : Finset E)
    (C : MatchingLinkComponent edges s t)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t) :
    ComponentFace edges h s t (leftMatchingComponent edges s t C) (rightMatchingComponent edges s t C) := by
  obtain ⟨ha,hb,_,_⟩ := matchingComponent_closures edges s t C
  obtain ⟨hua,hub⟩ := matchingComponent_blocker_unions edges s t C hedge h hh hs ht
  exact ⟨ha,hb,hua,hub,(matchingComponent_exchange edges s t hedge h (fun e => (hh e).le) hs ht C
    ).1⟩

theorem actual_component_nonempty_sides (edges : E → Finset V) (h : E → ℝ) (s t : Finset E)
    (C : MatchingLinkComponent edges s t)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t) :
    (leftMatchingComponent edges s t C).Nonempty ∧
      (rightMatchingComponent edges s t C).Nonempty := by
  classical
  obtain ⟨v,rfl⟩ := C.exists_rep
  obtain ⟨w,hw⟩ := matchingLinkGraph_no_isolated edges s t hedge h hh hs ht v
  cases v with
  | inl v =>
    cases w with
    | inl w => exact hw.elim
    | inr w =>
      exact ⟨⟨v.1,(mem_leftMatchingComponent edges s t _ _).mpr ⟨v.2,rfl⟩⟩,
        ⟨w.1,(mem_rightMatchingComponent edges s t _ _).mpr ⟨w.2,(Quot.sound hw).symm⟩⟩⟩
  | inr v =>
    cases w with
    | inr w => exact hw.elim
    | inl w =>
      exact ⟨⟨w.1,(mem_leftMatchingComponent edges s t _ _).mpr ⟨w.2,(Quot.sound hw).symm⟩⟩,
        ⟨v.1,(mem_rightMatchingComponent edges s t _ _).mpr ⟨v.2,rfl⟩⟩⟩

theorem componentLinks_card_swap (edges : E → Finset V) (a b : Finset E) :
    (componentLinks edges a b).card = (componentLinks edges b a).card := by
  classical
  apply Nat.cast_injective (R := ℝ)
  rw [componentLinks_card_real,componentLinks_card_real,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro e he
  unfold touchReal
  by_cases hd : Disjoint (edges e) (edges f)
  · rw [if_pos hd,if_pos hd.symm]
  · rw [if_neg hd,if_neg (fun H => hd H.symm)]

variable {edges : E → Finset V} {h : E → ℝ} {s t a b : Finset E}

theorem ComponentFace.left_blockers (F : ComponentFace edges h s t a b) {e : E}
    (he : e ∈ a) : blockers edges t e = blockers edges b e := by
  ext j
  simp only [blockers,Finset.mem_filter]
  constructor
  · rintro ⟨hjt,hd⟩
    have H : j ∈ blockers edges t e := Finset.mem_filter.mpr ⟨hjt,hd⟩
    exact ⟨F.left_union ▸ Finset.mem_biUnion.mpr ⟨e,he,H⟩,hd⟩
  · rintro ⟨hjb,hd⟩
    exact ⟨F.right_subset hjb,hd⟩

theorem ComponentFace.right_leaf_blockers (F : ComponentFace edges h s t a b)
    (A : BlockerAssignment edges h s) {f g : E} (hS : a = {f}) (hg : g ∈ b) :
    blockers edges s g = {f} := by
  have H := F.symm.left_blockers hg
  rw [hS] at H
  have hp : A.pivot g ∈ blockers edges ({f}:Finset E) g := H ▸ A.mem g
  ext j
  rw [H]
  simp only [blockers,Finset.mem_filter,Finset.mem_singleton] at hp ⊢
  refine ⟨fun H => H.1,fun H => ⟨H,?_⟩⟩
  rw [H,← hp.1]
  exact hp.2

theorem ComponentFace.star_pivot_exact (F : ComponentFace edges h s t a b)
    (A : BlockerAssignment edges h s) {f g : E} (hS : a = {f}) (hg : g ∈ b) :
    A.pivot g = f ∧ loss edges s h g = h f - h g := by
  have HB := F.right_leaf_blockers A hS hg
  exact ⟨by simpa [HB] using A.mem g,by simp [loss,HB]⟩

theorem ComponentFace.center_strict (F : ComponentFace edges h s t a b)
    (A : BlockerAssignment edges h t) {f : E} (hS : a = {f}) (hh : ∀ e, 0 < h e) :
    ordinaryChoiceMean A f = 0 := by
  have H := F.left_union
  have HW := F.balance.symm
  rw [hS,Finset.singleton_biUnion] at H
  rw [hS,Finset.sum_singleton,← H] at HW
  exact star_component_center_strict A f hh HW

#print axioms actual_component_face
#print axioms actual_component_nonempty_sides
#print axioms ComponentFace.star_pivot_exact
end
end FKS
