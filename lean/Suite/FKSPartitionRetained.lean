import Suite.FKSTiePartition
import Suite.FKSPartition
import Suite.FKSCriticalNeighborhood

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- A choice of a largest-weight actual blocker for every edge. -/
structure BlockerAssignment (edges : E → Finset V) (h : E → ℝ) (s : Finset E) where
  pivot : E → E
  mem : ∀ e, pivot e ∈ blockers edges s e
  highest : ∀ e f, f ∈ blockers edges s e → h f ≤ h (pivot e)

noncomputable def chooseBlockerAssignment (edges : E → Finset V) (h : E → ℝ)
    (s : Finset E) (he : ∀ e, (edges e).Nonempty) (hp : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) : BlockerAssignment edges h s := by
  classical
  have H (e : E) := Finset.exists_max_image (blockers edges s e) h
    (maximalWeight_meets edges he h hp s hs e)
  exact ⟨fun e => (H e).choose, fun e => (H e).choose_spec.1,
    fun e f hf => (H e).choose_spec.2 f hf⟩

variable {edges : E → Finset V} {h : E → ℝ} {s : Finset E}

def BlockerAssignment.tieClients (a : BlockerAssignment edges h s) (f : E) : Finset E :=
  open Classical in Finset.univ.filter fun e => a.pivot e = f ∧ 2 * loss edges s h e = h f

theorem BlockerAssignment.mem_tieClients (a : BlockerAssignment edges h s) (e f : E) :
    e ∈ a.tieClients f ↔ a.pivot e = f ∧ 2 * loss edges s h e = h f := by
  simp [BlockerAssignment.tieClients]

/-- The chosen representative is shortest when there are any ties. The
fallback is harmless since the pivot has no tied clients in that case. -/
noncomputable def BlockerAssignment.shortestTie (a : BlockerAssignment edges h s) (f : E) : E :=
  if H : (a.tieClients f).Nonempty then
    (Finset.exists_min_image _ (fun e => (edges e).card) H).choose
  else f

theorem BlockerAssignment.shortestTie_spec (a : BlockerAssignment edges h s) (e f : E)
    (he : e ∈ a.tieClients f) :
    a.shortestTie f ∈ a.tieClients f ∧ (edges (a.shortestTie f)).card ≤ (edges e).card := by
  classical
  unfold BlockerAssignment.shortestTie
  rw [dif_pos (show (a.tieClients f).Nonempty from ⟨e,he⟩)]
  have H := (Finset.exists_min_image (a.tieClients f) (fun x => (edges x).card) ⟨e,he⟩).choose_spec
  exact ⟨H.1,H.2 e he⟩

def BlockerAssignment.retained (a : BlockerAssignment edges h s) (c : E → Option V)
    (e : E) : Prop :=
  let f := a.pivot e
  2 * loss edges s h e < h f ∨
    (2 * loss edges s h e = h f ∧ tieGroup edges (a.shortestTie f) e = c f)

/-- Kept clients use a pivot label; rejected and unkept clients get their
own distinct singleton labels, even when the edge is itself a pivot. -/
noncomputable def BlockerAssignment.partLabel (a : BlockerAssignment edges h s)
    (c : E → Option V) (e : E) : E ⊕ E :=
  open Classical in if a.retained c e then Sum.inl (a.pivot e) else Sum.inr e

theorem matching_blockers_self (he : ∀ e, (edges e).Nonempty) (hm : Matching edges s)
    {e : E} (hes : e ∈ s) : blockers edges s e = {e} := by
  ext f
  simp only [blockers, Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨hfs,hd⟩
    by_contra hn
    exact hd (hm e hes f hfs (Ne.symm hn))
  · intro hf
    subst f
    refine ⟨hes,?_⟩
    obtain ⟨v,hv⟩ := he e
    exact fun hd => Finset.disjoint_left.mp hd hv hv

theorem BlockerAssignment.pivot_self (a : BlockerAssignment edges h s)
    (he : ∀ e, (edges e).Nonempty) (hm : Matching edges s) {e : E}
    (hes : e ∈ s) : a.pivot e = e := by
  simpa [matching_blockers_self he hm hes] using a.mem e

theorem BlockerAssignment.partLabel_pivot (a : BlockerAssignment edges h s) (c : E → Option V)
    (he : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hm : Matching edges s) {e : E} (hes : e ∈ s) :
    a.partLabel c e = Sum.inl e := by
  have hp := a.pivot_self he hm hes
  have hz : loss edges s h e = 0 := by simp [loss,matching_blockers_self he hm hes]
  have hr : a.retained c e := by
    unfold BlockerAssignment.retained
    exact Or.inl (by simpa [hp,hz] using hh e)
  simp [BlockerAssignment.partLabel,hr,hp]

/-- Actual partition from a single maximizing matching and its tie choices,
independent of any second matching. -/
theorem BlockerAssignment.retained_partition (a : BlockerAssignment edges h s)
    (c : E → Option V) (he : ∀ e, (edges e).Nonempty)
    (hh : ∀ e, 0 < h e) (hs : MaximalWeight edges h s) :
    CliquePartition edges (a.partLabel c) := by
  classical
  intro e j H
  by_cases herr : a.retained c e <;> by_cases hjrr : a.retained c j <;>
    simp only [BlockerAssignment.partLabel,herr,hjrr, if_true,if_false,
      Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at H
  · let f := a.pivot e
    have hf₁ : f ∈ blockers edges s e := a.mem e
    have hf₂ : f ∈ blockers edges s j := by simpa only [f,H] using a.mem j
    change 2 * loss edges s h e < h f ∨
      (2 * loss edges s h e = h f ∧ tieGroup edges (a.shortestTie f) e = c f) at herr
    rw [BlockerAssignment.retained, ← H] at hjrr
    change 2 * loss edges s h j < h f ∨
      (2 * loss edges s h j = h f ∧ tieGroup edges (a.shortestTie f) j = c f) at hjrr
    have hh0 (x : E) := (hh x).le
    rcases herr with he' | ⟨he',hec⟩ <;> rcases hjrr with hj' | ⟨hj',hjc⟩
    · exact Finset.not_disjoint_iff_nonempty_inter.mp
        (strict_meets_weak_client edges h s f e j he hh0 hs hf₁ hf₂ he' hj'.le)
    · exact Finset.not_disjoint_iff_nonempty_inter.mp
        (strict_meets_weak_client edges h s f e j he hh0 hs hf₁ hf₂ he' hj'.le)
    · exact Finset.not_disjoint_iff_nonempty_inter.mp (fun hd =>
        strict_meets_weak_client edges h s f j e he hh0 hs hf₂ hf₁ hj' he'.le hd.symm)
    · have Het : e ∈ a.tieClients f := (a.mem_tieClients e f).mpr ⟨rfl,he'⟩
      have Hjt : j ∈ a.tieClients f := (a.mem_tieClients j f).mpr ⟨H.symm,hj'⟩
      refine tieGroup_clique edges _ _ (a.shortestTie_spec e f Het).1 (fun x _ => he x)
        (fun i hi hm => ?_) e j Het Hjt (hec.trans hjc.symm)
      refine tied_clients_card_le_two edges h s i f he hh0 hs hm (fun x hx => ?_) (hh f) (fun x hx => ?_)
      · have hd := (a.mem_tieClients x f).mp (hi hx)
        simpa only [hd.1] using a.mem x
      · exact ((a.mem_tieClients x f).mp (hi hx)).2
  · subst j
    simpa using he e

#print axioms chooseBlockerAssignment
#print axioms BlockerAssignment.partLabel_pivot
#print axioms BlockerAssignment.retained_partition
end
end FKS
