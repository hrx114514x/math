import Suite.MatroidV10SparsePressureAccounting
import Suite.MatroidTightExceptionBudget
open scoped BigOperators
namespace MatroidBounds
section
variable {E C : Type} [Fintype C] [DecidableEq E]

/-- Manuscript (4): charge strictly cheaper original loads separately in each colour. -/
theorem sparse_equal_group_mass_le_colors_sub_cheaper
    (Q : Finset E) (slot cheaper : C → Finset E) (x z : E → ℝ)
    (hz : ∀ e, 0 ≤ z e) (hle : ∀ e, z e ≤ x e)
    (hCover : ∀ e ∈ Q, ∃ c, e ∈ slot c)
    (hDis : ∀ c, Disjoint (Q ∩ slot c) (cheaper c))
    (hCap : ∀ c, rankLoad z (Q ∩ slot c) + rankLoad x (cheaper c) ≤ 1) :
    rankLoad z Q ≤ (Fintype.card C : ℝ) - ∑ c, rankLoad x (cheaper c) := by
  classical
  have hSub : Q ⊆ (Finset.univ : Finset C).biUnion (fun c => Q ∩ slot c) := by
    intro e he
    obtain ⟨c,hc⟩ := hCover e he
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_inter.mpr ⟨he,hc⟩⟩
  have hStep : rankLoad z Q ≤ ∑ c, rankLoad z (Q ∩ slot c) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => hz e)).trans
      (rank_load_biUnion_le z hz Finset.univ _)
  have hBound : (∑ c, rankLoad z (Q ∩ slot c)) ≤
      ∑ c, (1 - rankLoad x (cheaper c)) :=
    Finset.sum_le_sum (fun c _ => (le_sub_iff_add_le).mpr (hCap c))
  exact hStep.trans (by simpa [Finset.sum_sub_distrib] using hBound)

/-- In an ordinary colour the entire cheaper original load consumes capacity,
not merely its clipped part. -/
theorem sparse_cheaper_ordinary_slot_cap
    (Q S : Finset E) (price x z : E → ℝ) (p : ℝ)
    (hx : ∀ e, 0 ≤ x e) (hzx : ∀ e, z e ≤ x e)
    (heq : ∀ e ∈ Q, price e = p) (hcap : rankLoad x S ≤ 1) :
    rankLoad z (Q ∩ S) + rankLoad x (S.filter (fun e => price e < p)) ≤ 1 := by
  classical
  have hD : Disjoint (Q ∩ S) (S.filter (fun e => price e < p)) := by
    refine Finset.disjoint_left.mpr (fun e ha hb => ?_)
    exact (lt_irrefl p) ((heq e (Finset.mem_inter.mp ha).1) ▸ (Finset.mem_filter.mp hb).2)
  have hU : (Q ∩ S) ∪ S.filter (fun e => price e < p) ⊆ S :=
    Finset.union_subset (fun _ he => (Finset.mem_inter.mp he).2) (Finset.filter_subset _ _)
  have hX : rankLoad z (Q ∩ S) ≤ rankLoad x (Q ∩ S) :=
    Finset.sum_le_sum (fun e _ => hzx e)
  have hS : rankLoad x ((Q ∩ S) ∪ S.filter (fun e => price e < p)) ≤ rankLoad x S :=
    Finset.sum_le_sum_of_subset_of_nonneg hU (fun e _ _ => hx e)
  unfold rankLoad at hS
  rw [Finset.sum_union hD] at hS
  exact (add_le_add_right hX _).trans (hS.trans hcap)

#print axioms sparse_equal_group_mass_le_colors_sub_cheaper
#print axioms sparse_cheaper_ordinary_slot_cap
end
end MatroidBounds
