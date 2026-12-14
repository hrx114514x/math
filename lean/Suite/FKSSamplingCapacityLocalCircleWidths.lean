import Suite.FKSSamplingCapacityTicketWidths
import Suite.FKSSamplingCapacitySingletonVertex

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 4800000
variable {E V : Type} [DecidableEq E] [DecidableEq V]

/-- The source's cyclic lay-out in literal sorted ticket coordinates.
All old prefix endpoints stay on D, all new job prefixes on m D,
and every reduced endpoint, displacement and cell length on D. -/
theorem cap_grid_local_circle_widths
    (ed : E→Finset V) (cap : V→ℕ) (v : V) (labels : List E) (w : E→ℕ)
    (L : List (ℕ×Finset E)) (hD : 0<capGridTicketMass L)
    (hw : ∀ e∈labels,w e≤capGridTicketMass L) :
    let T := capGridSortFree (capGridFree ed cap v) L
    let old (i : ℕ) := (T[i]?.getD (0,∅)).1
    let newW (i : ℕ) := (labels[i]?).elim 0 w
    let D := capGridTicketMass L
    let C := capGridCircleCuts T.length labels.length old newW
    (∀ i≤T.length,Nat.clog 2 (capacityTicketPrefix old i)≤Nat.clog 2 D) ∧
    (∀ i≤labels.length,Nat.clog 2 (capacityTicketPrefix newW i)≤
      Nat.clog 2 labels.length+Nat.clog 2 D) ∧
    ∀ r∈C, Nat.clog 2 r≤Nat.clog 2 D ∧
      Nat.clog 2 (capacityTicketNext D C r)≤Nat.clog 2 D ∧
      Nat.clog 2 (capGridCirclePiece T.length labels.length old newW r).1≤Nat.clog 2 D ∧
      ∀ i<labels.length,
        Nat.clog 2 (capGridCircleDistance D (capacityTicketPrefix newW i) r)≤Nat.clog 2 D := by
  intro T old newW D C
  have hT : capacityTicketPrefix old T.length=D := by
    have H := (cap_grid_sorted_free_prefix (capGridFree ed cap v) 0 L (0,∅)).2.1
    exact H
  have hD0 : 0<D := hD
  have hW (i : ℕ) (hi : i<labels.length) : newW i≤D := by
    change (labels[i]?).elim 0 w≤_
    rw [List.getElem?_eq_getElem hi,Option.elim_some]
    exact hw _ (List.getElem_mem hi)
  have hC : C⊆Finset.range D := by
    unfold C capGridCircleCuts
    apply Finset.union_subset
    · intro r hr
      exact Finset.mem_range.mpr ((Finset.mem_filter.mp hr).2.trans_eq hT)
    · rw [←hT]
      exact capacity_ticket_cuts_in_range _ _ _ (hT.symm ▸ hD0)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact Nat.clog_mono_right _ ((capacity_ticket_prefix_mono old hi).trans_eq hT)
  · intro i hi
    exact cap_grid_clog_mul_budget _ _ _
      ((cap_grid_prefix_le_mul _ _ _ (fun j hj=>hW j (hj.trans_le hi))).trans (Nat.mul_le_mul_right _ hi))
  · intro r hr
    have hr' := Finset.mem_range.mp (hC hr)
    have hNext := capacity_ticket_next_cap D C r
    refine ⟨Nat.clog_mono_right _ hr'.le,Nat.clog_mono_right _ hNext,?_,?_⟩
    · apply Nat.clog_mono_right
      change capacityTicketNext (capacityTicketPrefix old T.length) C r-r≤D
      rw [hT]
      exact (Nat.sub_le _ _).trans hNext
    · intro i _
      exact Nat.clog_mono_right _ (cap_grid_circle_distance_spec D _ r hD0 hr').1.le

#print axioms cap_grid_local_circle_widths
end FKS
