import Suite.FKSSamplingCapacitySingletonCharge
import Suite.FKSSamplingCapacitySortCharge
import Suite.FKSSamplingCapacityCutCharge

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 4000000
variable {E V : Type} [DecidableEq E] [DecidableEq V]

/-- Supplemental exact free-order comparisons and width scans for
the actual one-vertex program. The Finset order of the materialized
cut set is a cached table, not a charged structural enumeration. -/
def capGridSingletonVertexOverhead (ed : E→Finset V) (cap : V→ℕ) (v : V)
    (labels : List E) (w : E→ℕ) (L : List (ℕ×Finset E)) : ℕ :=
  let free := capGridFree ed cap v
  let T := capGridSortFree free L
  let B (i : ℕ) := (T[i]?.getD (0,∅)).1
  let W (i : ℕ) := (labels[i]?).elim 0 w
  let D := capacityTicketPrefix B T.length
  let C := capGridCircleCuts T.length labels.length B W
  (capGridSortCharged (fun a b : ℕ×Finset E=>decide (free b.2≤free a.2)) L).2+
    (∑ r∈C,((capGridNextCharged D C r).2+1))+
    (CapacityGridSlotInput.capGridLocalStartTapeCharge T.length B+
      CapacityGridSlotInput.capGridLocalStartTapeCharge (labels.length+1) W+labels.length+1)

def capGridSingletonOverheadEnvelope (S : ℕ) : ℕ :=
  S^2+S*(2*S+1)+2*(2*S+S*(2*S+1))+S

theorem cap_grid_singleton_vertex_overhead_bound (ed : E→Finset V) (cap : V→ℕ) (v : V)
    (labels : List E) (w : E→ℕ) (L : List (ℕ×Finset E)) (S : ℕ)
    (hS : L.length+labels.length+1≤S) :
    capGridSingletonVertexOverhead ed cap v labels w L≤capGridSingletonOverheadEnvelope S := by
  let free := capGridFree ed cap v
  let T := capGridSortFree free L
  let B (i : ℕ) := (T[i]?.getD (0,∅)).1
  let W (i : ℕ) := (labels[i]?).elim 0 w
  let D := capacityTicketPrefix B T.length
  let C := capGridCircleCuts T.length labels.length B W
  have hl : T.length=L.length := (cap_grid_sorted_free_perm _ _).length_eq
  have hc : C.card≤S := by
    have H := cap_grid_circle_cuts_unconditional_card T.length labels.length B W
    change C.card≤T.length+labels.length+1 at H
    exact H.trans (by omega)
  have hs : (capGridSortCharged (fun a b : ℕ×Finset E=>decide (free b.2≤free a.2)) L).2≤S^2 :=
    (cap_grid_sort_charged _ _).2.trans (Nat.pow_le_pow_left (by omega) _)
  have ht : (∑ r∈C,((capGridNextCharged D C r).2+1))≤S*(2*S+1) := by
    calc
      _ ≤ ∑ _∈C,(2*S+1) := by
        apply Finset.sum_le_sum
        intro c _
        have H := (cap_grid_next_charged_correct D C c).2
        exact Nat.add_le_add_right (H.trans (Nat.mul_le_mul_left _ hc)) _
      _ = C.card*(2*S+1) := by simp [nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  have hU : ∀ n≤S,∀ f, CapacityGridSlotInput.capGridLocalStartTapeCharge n f≤2*S+S*(2*S+1) := by
    intro n hn f
    refine (CapacityGridSlotInput.cap_grid_local_start_tape_charge n f).trans ?_
    gcongr
  have hB := hU T.length (by omega) B
  have hW := hU (labels.length+1) (by omega) W
  unfold capGridSingletonOverheadEnvelope
  change (capGridSortCharged (fun a b : ℕ×Finset E=>decide (free b.2≤free a.2)) L).2+
    (∑ r∈C,((capGridNextCharged D C r).2+1))+
    (CapacityGridSlotInput.capGridLocalStartTapeCharge T.length B+
      CapacityGridSlotInput.capGridLocalStartTapeCharge (labels.length+1) W+labels.length+1)≤_
  omega

def capGridSingletonSweepOverhead (ed : E→Finset V) (cap : V→ℕ) (labels : V→List E) (w : E→ℕ) :
    List V→List (ℕ×Finset E)→ℕ
  | [],_ => 0
  | v::vs,L =>
    capGridSingletonVertexOverhead ed cap v (labels v) w L+
      capGridSingletonSweepOverhead ed cap labels w vs (capGridSingletonVertex ed cap v (labels v) w L)

theorem cap_grid_singleton_sweep_overhead_bound
    (ed : E→Finset V) (cap : V→ℕ) (labels : V→List E) (w : E→ℕ) (vs : List V)
    (L : List (ℕ×Finset E)) (m S : ℕ) (hl : ∀ v,(labels v).length≤m)
    (hS : L.length+vs.length*(m+1)≤S) :
    capGridSingletonSweepOverhead ed cap labels w vs L≤vs.length*capGridSingletonOverheadEnvelope S := by
  induction vs generalizing L with
  | nil => simp [capGridSingletonSweepOverhead]
  | cons v vs ih =>
    let M := capGridSingletonVertex ed cap v (labels v) w L
    have hM : M.length≤L.length+(labels v).length+1 :=
      cap_grid_singleton_vertex_len_unconditional ed cap v (labels v) w L
    have hV := hl v
    simp only [List.length_cons,Nat.add_mul,one_mul] at hS
    have hNow : L.length+(labels v).length+1≤S := by omega
    have hNext : M.length+vs.length*(m+1)≤S := by omega
    have H := Nat.add_le_add (cap_grid_singleton_vertex_overhead_bound ed cap v (labels v) w L S hNow)
      (ih M hNext)
    simpa only [capGridSingletonSweepOverhead,List.length_cons,Nat.add_mul,one_mul,
      Nat.add_comm (vs.length * _)] using H

#print axioms cap_grid_singleton_sweep_overhead_bound
end FKS
