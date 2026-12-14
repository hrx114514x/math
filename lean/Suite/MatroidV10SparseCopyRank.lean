import Suite.MatroidV10SparseCopyProjection
import Suite.MatroidV10MinimalCritical
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E F : Type} [DecidableEq E] [DecidableEq F]

/-- Parallel-copy pullback preserves the finite loopless rank axioms. -/
theorem sparse_parallel_copy_rank_axioms {C : Type}
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r) (π : F → E) :
    FiniteRankAxioms (fun c S => r c (S.image π)) := by
  classical
  constructor
  · intro c; simpa using hr.zero c
  · intro c S; exact (hr.cardLe c _).trans Finset.card_image_le
  · intro c f; simpa using hr.singleton c (π f)
  · intro c A B h; exact hr.mono _ (Finset.image_subset_image h)
  · intro c A B
    rw [Finset.image_union]
    have h : (A∩B).image π⊆(A.image π)∩(B.image π) := by
      intro e he
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hf
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem π ha,Finset.mem_image_of_mem π hb⟩
    exact (Nat.add_le_add_left (hr.mono c h) _).trans (hr.submod c _ _)

/-- Rank by distinct resolved slots is the genuine loopless
partition-matroid rank, not merely a weight check at w. -/
theorem sparse_resolved_slot_rank_axioms
    (slot : F → E) :
    FiniteRankAxioms (fun (_ : Unit) S => (S.image slot).card) := by
  apply sparse_parallel_copy_rank_axioms (fun (_ : Unit) (S : Finset E) => S.card) _ slot
  constructor
  · intro _; simp
  · intro _ _; exact le_rfl
  · intro _ _; simp
  · intro _ _ _ h; exact Finset.card_le_card h
  · intro _ A B; exact (Finset.card_union_add_card_inter A B).le

/-- Unit capacity on each resolved slot gives every subset rank
inequality of that new partition matroid. -/
theorem sparse_resolved_slot_rank_feasible [Fintype F]
    (slot : F → E) (w : F → ℝ) (hw : ∀ f,0≤w f)
    (hSlot : ∀ v,rankLoad w (Finset.univ.filter (fun f => slot f=v))≤1) :
    ∀ S : Finset F,rankLoad w S≤(S.image slot).card := by
  classical
  intro S
  have hMass : rankLoad w S = ∑ v ∈ S.image slot, rankLoad w (S.filter (fun f => slot f=v)) := by
    unfold rankLoad
    exact (Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image.mpr ⟨f,hf,rfl⟩) w).symm
  rw [hMass]
  have h := Finset.sum_le_sum (s := S.image slot) (g := fun _ => (1:ℝ)) (fun v _ =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.subset_univ S))
      (fun f _ _ => hw f)).trans (hSlot v))
  simpa using h

#print axioms sparse_parallel_copy_rank_axioms
#print axioms sparse_resolved_slot_rank_axioms
#print axioms sparse_resolved_slot_rank_feasible
end
end MatroidBounds
