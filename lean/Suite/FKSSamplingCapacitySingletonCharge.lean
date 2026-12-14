import Suite.FKSSamplingCapacitySingletonSweep
import Suite.FKSSamplingCapacityCircleCharge

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 4500000
set_option linter.unusedSectionVars false
variable {E V : Type} [DecidableEq E] [DecidableEq V]

def capGridSingletonVertexDrawingCharge (ed : E→Finset V) (cap : V→ℕ) (v : V)
    (labels : List E) (w : E→ℕ) (L : List (ℕ×Finset E)) : ℕ :=
  let T := capGridSortFree (capGridFree ed cap v) L
  let b (i : ℕ) := (T[i]?.getD (0,∅)).1
  let W (i : ℕ) := (labels[i]?).elim 0 w
  let D := capacityTicketPrefix b T.length
  ∑ r∈capGridCircleCuts T.length labels.length b W,
    (capGridCircleFilterCharged D labels.length W r).2

theorem cap_grid_circle_cuts_unconditional_card (n m : ℕ) (b w : ℕ→ℕ) :
    (capGridCircleCuts n m b w).card≤n+m+1 := by
  unfold capGridCircleCuts
  exact (Finset.card_union_le _ _).trans (by
    have A := capacity_base_cuts_card n b
    have B := capacity_ticket_cuts_card (capacityTicketPrefix b n) m w
    omega)

theorem cap_grid_singleton_vertex_charge_bound (ed : E→Finset V) (cap : V→ℕ) (v : V)
    (labels : List E) (w : E→ℕ) (L : List (ℕ×Finset E)) :
    capGridSingletonVertexDrawingCharge ed cap v labels w L≤
      (L.length+labels.length+1)*(labels.length*(2*labels.length+6)) := by
  let T := capGridSortFree (capGridFree ed cap v) L
  let b (i : ℕ) := (T[i]?.getD (0,∅)).1
  let W (i : ℕ) := (labels[i]?).elim 0 w
  let D := capacityTicketPrefix b T.length
  let C := capGridCircleCuts T.length labels.length b W
  let M := labels.length*(2*labels.length+6)
  have hLen : T.length=L.length := (cap_grid_sorted_free_perm _ _).length_eq
  have hC := cap_grid_circle_cuts_unconditional_card T.length labels.length b W
  change C.card≤T.length+labels.length+1 at hC
  rw [hLen] at hC
  change (∑ r∈C,(capGridCircleFilterCharged D labels.length W r).2)≤_
  calc
    _ ≤ ∑ _∈C,M := Finset.sum_le_sum (fun r _=>(cap_grid_circle_filter_charge D labels.length W r).2)
    _ = C.card*M := by simp [nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hC

theorem cap_grid_singleton_vertex_len_unconditional
    (ed : E→Finset V) (cap : V→ℕ) (v : V)
    (labels : List E) (w : E→ℕ) (L : List (ℕ×Finset E)) :
    (capGridSingletonVertex ed cap v labels w L).length≤L.length+labels.length+1 := by
  unfold capGridSingletonVertex capGridRestoreVertexStates capGridRestoreVertexPieces
  simp only [List.length_map,Finset.length_sort]
  have h := cap_grid_circle_cuts_unconditional_card (capGridSortFree (capGridFree ed cap v) L).length
    labels.length (fun i=>((capGridSortFree (capGridFree ed cap v) L)[i]?.getD (0,∅)).1)
    (fun i=>(labels[i]?).elim 0 w)
  rw [(cap_grid_sorted_free_perm _ _).length_eq] at h ⊢
  -- Keep the occurrence in the type of the membership-indexed cut table.
  exact h

def capGridSingletonSweepCharged (ed : E→Finset V) (cap : V→ℕ) (labels : V→List E) (w : E→ℕ) :
    List V→List (ℕ×Finset E)→List (ℕ×Finset E)×ℕ
  | [],L => (L,0)
  | v::vs,L =>
    let T := capGridSingletonSweepCharged ed cap labels w vs (capGridSingletonVertex ed cap v (labels v) w L)
    (T.1,capGridSingletonVertexDrawingCharge ed cap v (labels v) w L+T.2)

theorem cap_grid_singleton_sweep_charged_result
    (ed : E→Finset V) (cap : V→ℕ) (labels : V→List E) (w : E→ℕ) (vs : List V)
    (L : List (ℕ×Finset E)) :
    (capGridSingletonSweepCharged ed cap labels w vs L).1=capGridSingletonSweep ed cap labels w vs L := by
  induction vs generalizing L with
  | nil => rfl
  | cons v vs ih => exact ih _

theorem cap_grid_singleton_sweep_charged_bound
    (ed : E→Finset V) (cap : V→ℕ) (labels : V→List E) (w : E→ℕ) (vs : List V)
    (L : List (ℕ×Finset E)) (m S : ℕ) (hl : ∀ v,(labels v).length≤m)
    (hS : L.length+vs.length*(m+1)≤S) :
    (capGridSingletonSweepCharged ed cap labels w vs L).2≤vs.length*(S*(m*(2*m+6))) := by
  induction vs generalizing L with
  | nil => simp [capGridSingletonSweepCharged]
  | cons v vs ih =>
    let M := capGridSingletonVertex ed cap v (labels v) w L
    have hM := cap_grid_singleton_vertex_len_unconditional ed cap v (labels v) w L
    have hV := hl v
    simp only [List.length_cons,Nat.add_mul,one_mul] at hS
    have hM0 : M.length≤L.length+(labels v).length+1 := hM
    have hNow : L.length+(labels v).length+1≤S := by omega
    have hNext : M.length+vs.length*(m+1)≤S := by omega
    have hCharge := cap_grid_singleton_vertex_charge_bound ed cap v (labels v) w L
    have hB : (L.length+(labels v).length+1)*((labels v).length*(2*(labels v).length+6))≤
        S*(m*(2*m+6)) := by gcongr
    have H := Nat.add_le_add (hCharge.trans hB) (ih M hNext)
    simpa only [capGridSingletonSweepCharged,List.length_cons,Nat.add_mul,one_mul,
      Nat.add_comm (vs.length * _)] using H

#print axioms cap_grid_singleton_sweep_charged_result
#print axioms cap_grid_singleton_sweep_charged_bound
end FKS
