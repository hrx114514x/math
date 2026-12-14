import Suite.MatroidV22SparseMixedDirectRank
import Suite.MatroidV22PrivateRoundAfterClip

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

/-- Exact second-contraction charge: in each color a zeroed own heavy
slot pays its full current mass from the unit rank-drop budget, so
that mass is not charged to another owner's group. -/
theorem private_second_clip_save_own_slot
    (color : V → C) (Own : Finset V) (slot : C → V) (hSlot : ∀ c,color (slot c)=c)
    (p q : V → ℝ) (hDown : ∀ v,q v≤p v)
    (hPer : ∀ c,(∑ v∈Finset.univ.filter (fun v => color v=c),(p v-q v))≤1)
    (hZero : ∀ c,slot c∈Own → q (slot c)=0) :
    (∑ v∈Finset.univ\Own,(p v-q v))≤
      ∑ c : C, if slot c∈Own then (1-p (slot c)) else 1 := by
  classical
  let diff (v : V) := p v-q v
  have hDiff (v : V) : 0≤diff v := sub_nonneg.mpr (hDown v)
  change rankLoad diff (Finset.univ\Own)≤_
  rw [← sparse_direct_volume_partition color diff (Finset.univ\Own)]
  apply Finset.sum_le_sum
  intro c _
  let S := (Finset.univ\Own).filter (fun v => color v=c)
  let U := (Finset.univ : Finset V).filter (fun v => color v=c)
  have hSU : S⊆U := fun _ he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  have hSlotU : slot c∈U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hSlot c⟩
  change rankLoad diff S≤_
  by_cases hc : slot c∈Own
  · rw [if_pos hc]
    have hNot : slot c∉S := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hc
    have hIns := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset hSlotU hSU)
      (fun v _ _ => hDiff v)
    rw [Finset.sum_insert hNot] at hIns
    have hOne := hPer c
    change diff (slot c)+rankLoad diff S≤rankLoad diff U at hIns
    change rankLoad diff U≤1 at hOne
    have he : diff (slot c)=p (slot c) := by simp [diff,hZero c hc]
    linarith only [hIns,hOne,he]
  · rw [if_neg hc]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSU (fun v _ _ => hDiff v)).trans (hPer c)

#print axioms private_second_clip_save_own_slot
end
end MatroidBounds
