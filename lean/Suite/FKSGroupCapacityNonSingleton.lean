import Suite.FKSGroupCapacitySlots
import Suite.FKSGroupCapacityAnchorChoice
import Suite.FKSGroupCapacityFill
import Suite.FKSRetainBudgetComplete

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E V : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]

/-- Positive nonsingleton jobs admit an actual anchored placement into
the integer number of unit slots. This version uses no special fractional
slot and leaves singleton restoration to the corresponding addendum. -/
theorem capacity_nonsingleton_placement (ed : E → Finset V) (cap : V→ℕ) (x : E→ℝ)
    (hx : ∀ e, 0<x e ∧ x e≤1) (hr : ∀ e, 2≤(ed e).card)
    (hcap : ∀ v, (∑ e ∈ incidentEdges ed v,x e)≤(cap v:ℝ)) :
    Nonempty (AnchorPlacement ed cap x) := by
  classical
  obtain ⟨anchor,hanchor,hbudget⟩ :=
    capacity_designated_light_anchors ed x (fun e => (hx e).1.le) hr
  let T (v : V) := Finset.univ.filter (fun e => anchor e=v)
  have hT (v : V) (e : E) (he : e∈T v) : anchor e=v := (Finset.mem_filter.mp he).2
  have hsub (v : V) : T v⊆incidentEdges ed v := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT v e he ▸ hanchor e⟩
  have place_exists (v : V) :
      ∃ φ : ↥(T v)→Fin (cap v), ∀ j,placedSlotLoad x (T v) φ j≤1 := by
    by_cases hn : (T v).Nonempty
    · obtain ⟨e,he,hmax,H⟩ := hbudget v (T v) (hT v) hn
      have hcap' : (∑ e ∈ T v,x e) ≤ (cap v:ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (hsub v) (fun e _ _ => (hx e).1.le)).trans (hcap v)
      have HE : x e≤(cap v:ℝ) :=
        (Finset.single_le_sum (f:=x) (fun f _ => (hx f).1.le) he).trans hcap'
      have hpos : 1≤cap v := by
        have H : (0:ℝ)<cap v := (hx e).1.trans_le HE
        exact_mod_cast H
      exact paired_jobs_to_unit_slots x (T v) (cap v) (fun j _ => ⟨(hx j).1.le,(hx j).2⟩)
        hpos hcap' e he (H.trans (hcap v))
    · let φ (e : ↥(T v)) : Fin (cap v) := (hn ⟨e.1,e.2⟩).elim
      have hEmpty : T v=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      refine ⟨φ,fun j => ?_⟩
      haveI : IsEmpty (↥(T v)) := ⟨fun e => hn ⟨e.1,e.2⟩⟩
      simp [placedSlotLoad]
  let φ (v : V) := (place_exists v).choose
  have Hφ (v : V) (j : Fin (cap v)) : placedSlotLoad x (T v) (φ v) j≤1 := (place_exists v).choose_spec j
  have self_mem (e : E) : e ∈ T (anchor e) := by simp [T]
  let selected (e : E) (v : V) : Option (Fin (cap v)) :=
    if hv : anchor e=v then some (φ v ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩) else none
  let anchor_slot (e : E) := φ (anchor e) ⟨e,self_mem e⟩
  refine ⟨⟨anchor,hanchor,anchor_slot,selected,?_,fun _ _ => 1,by simp,?_,?_⟩⟩
  · intro e
    simp [selected,anchor_slot]
  · intro v j
    let f (e : E) := if H : e∈T v then if φ v ⟨e,H⟩=j then x e else 0 else 0
    have HQ : (∑ e∈T v,f e)≤1 := (Finset.sum_subtype (T v) (fun _ => Iff.rfl) f).trans_le (by
      have H := Hφ v j
      unfold placedSlotLoad at H
      convert H using 1
      apply Finset.sum_congr rfl
      intro e _
      simp [f,e.2])
    change (∑ e ∈ T v, (if H : e∈T v then if φ v ⟨e,H⟩=j then x e else 0 else 0)) ≤ 1 at HQ
    have Hed : (∑ e ∈ incidentEdges ed v, if selected e v = some j then x e else 0) =
        ∑ e ∈ T v,(if H : e∈T v then if φ v ⟨e,H⟩=j then x e else 0 else 0) := by
      unfold incidentEdges T
      rw [Finset.sum_filter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases H : anchor e=v
      · have HE : v∈ed e := H ▸ hanchor e
        simp [selected,T,H,HE]
      · simp [selected,T,H]
    unfold designatedLoad
    rw [Hed]
    exact HQ
  · intro v
    simpa [nsmul_eq_mul] using hcap v

/-- The integer-capacity conclusion for positive nonsingletons, with
exact rank-dependent marginals and at most one copy of each original
edge. No singleton or polynomial-support conclusion is asserted. -/
theorem capacity_FKS_positive_nonsingletons (ed : E → Finset V) (cap : V→ℕ) (x : E→ℝ)
    (hx : ∀ e, 0<x e ∧ x e≤1) (hr : ∀ e, 2≤(ed e).card)
    (hcap : ∀ v, (∑ e ∈ incidentEdges ed v,x e)≤(cap v:ℝ)) :
    ∃ q : Finset E → ℝ, CapacityLaw ed cap q ∧
      ∀ e, marginal q e=discount (ed e).card*x e := by
  obtain ⟨A⟩ := capacity_nonsingleton_placement ed cap x hx hr hcap
  let F := A.fill (fun e => (hx e).1.le)
  let C := F.buildRefinement (fun e => (hx e).1.le)
  exact C.project_from_unit_FKS general_nonuniform_FKS
    (fun e => Finset.card_pos.mp (show 0<(ed e).card by have H := hr e; omega))

#print axioms capacity_nonsingleton_placement
#print axioms capacity_FKS_positive_nonsingletons
end
end FKS
