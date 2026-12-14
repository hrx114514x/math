import Suite.FKSEqualityGapAccounting
import Suite.FKSPartitionUniform

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s : Finset E}

def BlockerAssignment.singletonGap (a : BlockerAssignment ed h s)
    (c : E → Option V) (x : E → ℝ) (e : E) : ℝ := open Classical in
  if a.retained c e then 0 else ((ed e).card-1 : ℝ)*(edgeMass ed x e)^2

def BlockerAssignment.partitionGap (a : BlockerAssignment ed h s)
    (c : E → Option V) (x : E → ℝ) : ℝ :=
  ∑ e, a.singletonGap c x e

def BlockerAssignment.meanGap (a : BlockerAssignment ed h s) (x : E → ℝ) : ℝ :=
  (∑ c ∈ a.allTieChoices, a.partitionGap c x)/(a.allTieChoices.card:ℝ)

theorem BlockerAssignment.singletonGap_nonneg (a : BlockerAssignment ed h s)
    (c : E → Option V) (x : E → ℝ) (e : E) (hr : 1 ≤ (ed e).card) :
    0 ≤ a.singletonGap c x e := by
  have Hr : (1:ℝ) ≤ (ed e).card := by exact_mod_cast hr
  unfold BlockerAssignment.singletonGap
  split
  · exact le_rfl
  · exact mul_nonneg (sub_nonneg.mpr Hr) (sq_nonneg _)

theorem BlockerAssignment.singletonGap_positive (a : BlockerAssignment ed h s)
    (c : E → Option V) (x : E → ℝ) (e : E) (hr : 2 ≤ (ed e).card)
    (hx : 0 < x e) (hu : ¬ a.retained c e) :
    0 < a.singletonGap c x e := by
  have Hr : (2:ℝ) ≤ (ed e).card := by exact_mod_cast hr
  rw [BlockerAssignment.singletonGap,if_neg hu]
  exact mul_pos (sub_pos.mpr (lt_of_lt_of_le (by norm_num) Hr))
    (pow_pos (mul_pos (div_pos one_pos (rankFactor_pos (by omega))) hx) _)

theorem BlockerAssignment.partitionGap_nonneg (a : BlockerAssignment ed h s)
    (c : E → Option V) (x : E → ℝ) (hr : ∀ e, 1 ≤ (ed e).card) :
    0 ≤ a.partitionGap c x :=
  Finset.sum_nonneg (fun e _ => a.singletonGap_nonneg c x e (hr e))

theorem BlockerAssignment.meanGap_nonneg (a : BlockerAssignment ed h s)
    (x : E → ℝ) (hr : ∀ e, 1 ≤ (ed e).card) : 0 ≤ a.meanGap x :=
  div_nonneg (Finset.sum_nonneg (fun c _ => a.partitionGap_nonneg c x hr)) (by positivity)

theorem BlockerAssignment.zero_meanGap_implies_all_retained (a : BlockerAssignment ed h s)
    (x : E → ℝ) (hr : ∀ e, 2 ≤ (ed e).card) (hx : ∀ e, 0 < x e)
    (h0 : a.meanGap x = 0) (c : E → Option V) (hc : c ∈ a.allTieChoices) (e : E) :
    a.retained c e := by
  classical
  by_contra hu
  have H := a.singletonGap_positive c x e (hr e) (hx e) hu
  have E1 := Finset.single_le_sum (s := (Finset.univ : Finset E))
    (fun f _ => a.singletonGap_nonneg c x f ((by decide : 1 ≤ 2).trans (hr f))) (Finset.mem_univ e)
  have Hc : 0 < a.partitionGap c x := H.trans_le E1
  have E2 := Finset.single_le_sum (s:=a.allTieChoices)
      (fun c _ => a.partitionGap_nonneg c x (fun e => (by decide : 1 ≤ 2).trans (hr e))) hc
  have hn : (0:ℝ) < (a.allTieChoices.card:ℝ) := by exact_mod_cast a.allTieChoices_nonempty.card_pos
  have Hmean : 0 < a.meanGap x := div_pos (Hc.trans_le E2) hn
  exact (ne_of_gt Hmean) h0

#print axioms BlockerAssignment.zero_meanGap_implies_all_retained
end
end FKS
