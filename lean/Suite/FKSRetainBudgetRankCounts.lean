import Suite.FKSRetainBudgetStarResidual

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F]

/-- Physical leaves mapped to any collection of ranks spend distinct
ground points; the count uses actual edges, not an assumed capacity. -/
theorem ActualStarPartition.cover_rank_count
    {ed : F → Finset V} (S : ActualStarPartition ed) (edges : E → Finset V)
    (side : Finset E) (cover : F → E) (keep : E → Prop) [DecidablePred keep]
    (hcover : ∀ e ∈ S.two, cover e ∈ side ∧ S.leaf e ∈ edges (cover e)) :
    (S.two.filter (fun e => keep (cover e))).card ≤
      ∑ g ∈ side.filter keep, (edges g).card := by
  classical
  let W := S.two.filter (fun e => keep (cover e))
  let Q := side.filter keep
  have hinj : Set.InjOn S.leaf (W : Set F) := fun _ he _ hf hp =>
    S.leaf_inj ((Finset.mem_filter.mp (show _ ∈ W from he)).1)
      ((Finset.mem_filter.mp (show _ ∈ W from hf)).1) hp
  have hs : W.image S.leaf ⊆ Q.biUnion edges := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hside,hv⟩ := hcover e (Finset.mem_filter.mp he).1
    exact Finset.mem_biUnion.mpr ⟨cover e, Finset.mem_filter.mpr
      ⟨hside,(Finset.mem_filter.mp he).2⟩,hv⟩
  have H := (Finset.card_le_card hs).trans (Finset.card_biUnion_le (s:=Q) (t:=edges))
  rw [Finset.card_image_of_injOn hinj] at H
  exact H

theorem clippedLeafResidual_le_third (m : ℕ) : clippedLeafResidual m ≤ 1/3 := by
  have hpos : (0:ℝ) < (max 4 m:ℕ) := by exact_mod_cast (by omega : 0 < max 4 m)
  unfold clippedLeafResidual
  apply (div_le_iff₀ (mul_pos (by norm_num) hpos)).mpr
  linarith

theorem ActualStarPartition.localResidual_le_third
    {ed : F → Finset V} (S : ActualStarPartition ed) (rank : F → ℕ) (dbl : Bool) :
    S.localResidual rank dbl ≤ 1/3 := by
  unfold ActualStarPartition.localResidual
  split
  · unfold fourChoice
    split <;> norm_num
  · exact (min_le_right _ _).trans (clippedLeafResidual_le_third _)

/-- With one physical covering edge, the residual is identically zero:
ranks ≥5 cover no cheap leaves; rank below 4 cannot cover four;
rank exactly 4 invokes the all-rank-at-least-four exception. -/
theorem ActualStarPartition.localResidual_single_cover
    {ed : F → Finset V} (S : ActualStarPartition ed) (edges : E → Finset V)
    (g : E) (hcover : ∀ e ∈ S.two, S.leaf e ∈ edges g) (dbl : Bool) :
    S.localResidual (fun _ => (edges g).card) dbl = 0 := by
  have H := S.cover_rank_count edges {g} (fun _ => g) (fun _ => True)
    (fun e he => ⟨by simp,hcover e he⟩)
  simp at H
  by_cases Hhi : 5 ≤ (edges g).card
  · have Hb : ¬ (edges g).card < 5 := not_lt.mpr Hhi
    by_cases Ht : S.two.card = 4
    · rw [ActualStarPartition.localResidual,if_pos Ht,fourChoice,if_pos]
      exact Or.inr (Or.inl (fun e he => (by decide : 4 ≤ 5).trans Hhi))
    · rw [ActualStarPartition.localResidual,if_neg Ht]
      have Hf : (S.two.filter (fun _ => (edges g).card < 5)) = ∅ := by
        ext e
        simp [Hb]
      rw [Hf,Finset.card_empty,clippedLeafResidual_zero 0 (by decide)]
      unfold coverlistR
      exact min_eq_right (le_max_left _ _)
  · have Ht : S.two.card = 4 := by have h₄ := S.large_enough; omega
    have Hg : 4 ≤ (edges g).card := by omega
    rw [ActualStarPartition.localResidual,if_pos Ht,fourChoice,if_pos]
    exact Or.inr (Or.inl (fun e he => Hg))

#print axioms ActualStarPartition.cover_rank_count
#print axioms ActualStarPartition.localResidual_le_third
#print axioms ActualStarPartition.localResidual_single_cover
end
end FKS
