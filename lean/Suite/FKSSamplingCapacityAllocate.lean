import Suite.FKSSamplingCapacityGlobal
import Suite.FKSSamplingCapacityOverlap

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 5800000
set_option linter.unusedSectionVars false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

def capGridAssigned (ed : Fin m→Finset V) (mass : Fin m→ℕ)
    (pick : Fin m→V→Option ℕ) (v : V) (j : ℕ) : ℕ :=
  ∑ e : Fin m,if v∈ed e ∧ pick e v=some j then mass e else 0

/-- Concrete finite placement data from the pairing/matching/packing stage.
The residual fill below is executable, not a new choice of a law. Besides
unit slots it accepts the one exceptional fractional slot on the same grid. -/
structure CapacityGridAnchored (ed : Fin m→Finset V) (cap : V→ℕ) where
  scale : ℕ
  scale_pos : 0<scale
  mass : Fin m→ℕ
  mass_pos : ∀ e,0<mass e
  mass_le : ∀ e,mass e≤scale
  pick : Fin m→V→Option ℕ
  pick_valid : ∀ e v j,pick e v=some j→j<cap v
  anchor : Fin m→V
  anchor_mem : ∀ e,anchor e∈ed e
  anchor_slot : (e : Fin m)→Fin (cap (anchor e))
  anchor_pick : ∀ e,pick e (anchor e)=some (anchor_slot e).val
  limit : V→ℕ→ℕ
  limit_le : ∀ v j,j<cap v→limit v j≤scale
  assigned_fits : ∀ v j,j<cap v→capGridAssigned ed mass pick v j≤limit v j
  total_fits : ∀ v,(∑ e∈incidentEdges ed v,mass e)≤capacityTicketPrefix (limit v) (cap v)

namespace CapacityGridAnchored
variable {ed : Fin m→Finset V} {cap : V→ℕ} (A : CapacityGridAnchored ed cap)

def freeJob (v : V) (i : ℕ) : ℕ :=
  if hi : i<m then let e : Fin m := ⟨i,hi⟩
    if v∈ed e ∧ A.pick e v=none then A.mass e else 0
  else 0

def freeSlot (v : V) (j : ℕ) : ℕ :=
  A.limit v j-capGridAssigned ed A.mass A.pick v j

def allocation (e : Fin m) (v : V) (j : ℕ) : ℕ :=
  if v∈ed e then
    match A.pick e v with
    | some k => if j=k then A.mass e else 0
    | none => capGridResidualFill (A.freeJob v) (A.freeSlot v) e.val j
  else 0

theorem unassigned_plus_assigned (v : V) :
    capacityTicketPrefix (A.freeJob v) m +
      capacityTicketPrefix (capGridAssigned ed A.mass A.pick v) (cap v)=
      ∑ e∈incidentEdges ed v,A.mass e := by
  unfold capacityTicketPrefix capGridAssigned
  rw [←Fin.sum_univ_eq_sum_range (A.freeJob v) m,Finset.sum_comm,←Finset.sum_add_distrib,
    incidentEdges,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  have hi : e.val<m := e.isLt
  simp only [freeJob,dif_pos hi,Fin.eta]
  by_cases hv : v∈ed e
  · simp only [hv,true_and,if_true]
    cases h : A.pick e v with
    | none => simp [h]
    | some j =>
      simp only [h,Option.some_ne_none,if_false,zero_add,Option.some.injEq]
      simp only [Finset.sum_ite_eq,Finset.mem_range,if_pos (A.pick_valid _ _ _ h)]
  · simp [hv]

theorem free_fits (v : V) :
    capacityTicketPrefix (A.freeJob v) m≤capacityTicketPrefix (A.freeSlot v) (cap v) := by
  have H (j : ℕ) (hj : j∈Finset.range (cap v)) :
      A.freeSlot v j+capGridAssigned ed A.mass A.pick v j=A.limit v j :=
    Nat.sub_add_cancel (A.assigned_fits v j (Finset.mem_range.mp hj))
  have Htot := Finset.sum_congr rfl H
  rw [Finset.sum_add_distrib] at Htot
  change capacityTicketPrefix (A.freeSlot v) (cap v)+
    capacityTicketPrefix (capGridAssigned ed A.mass A.pick v) (cap v)=
    capacityTicketPrefix (A.limit v) (cap v) at Htot
  have H₁ := A.unassigned_plus_assigned v
  have H₂ := A.total_fits v
  omega

theorem allocation_row (e : Fin m) (v : V) (hv : v∈ed e) :
    capacityTicketPrefix (A.allocation e v) (cap v)=A.mass e := by
  unfold capacityTicketPrefix allocation
  cases h : A.pick e v with
  | some j =>
    simp only [hv,if_true,h,Finset.sum_ite_eq',Finset.mem_range,if_pos (A.pick_valid _ _ _ h)]
  | none =>
    simp only [hv,if_true,h]
    rw [cap_grid_residual_fill_row (A.freeJob v) (A.freeSlot v) (cap v) m e.val e.isLt (A.free_fits v)]
    simp only [freeJob,dif_pos e.isLt,Fin.eta,hv,h,true_and,if_true]

private theorem allocation_sum_at (v : V) (j : ℕ) :
    (∑ e∈incidentEdges ed v,A.allocation e v j)≤
      capGridAssigned ed A.mass A.pick v j+
        ∑ i∈Finset.range m,capGridResidualFill (A.freeJob v) (A.freeSlot v) i j := by
  unfold incidentEdges
  rw [Finset.sum_filter,←Fin.sum_univ_eq_sum_range
    (fun i=>capGridResidualFill (A.freeJob v) (A.freeSlot v) i j) m]
  unfold capGridAssigned
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  by_cases hv : v∈ed e
  · simp only [allocation,hv,true_and,if_true]
    cases h : A.pick e v with
    | none => simp [h]
    | some k =>
      by_cases hk : j=k
      · subst k
        simp [h]
      · have nh := Ne.symm hk
        simp [h,hk,nh]
  · simp [hv]

theorem allocation_column (v : V) (j : ℕ) (hj : j<cap v) :
    (∑ e∈incidentEdges ed v,A.allocation e v j)≤A.limit v j := by
  refine (A.allocation_sum_at v j).trans ?_
  refine (Nat.add_le_add_left (cap_grid_residual_fill_column (A.freeJob v) (A.freeSlot v) m j) _).trans ?_
  unfold freeSlot
  rw [Nat.add_sub_of_le (A.assigned_fits v j hj)]

/-- Exact physical slot front end after unsplit packing: all jobs,
limits, residual fills, and clone-cut lengths share the original grid. -/
def toGridSlots : CapacityGridSlotInput ed cap where
  scale := A.scale
  scale_pos := A.scale_pos
  edge := A.mass
  edge_pos := A.mass_pos
  edge_le := A.mass_le
  entry := A.allocation
  row_total := A.allocation_row
  col_le := fun v j=>(A.allocation_column v j.val j.isLt).trans (A.limit_le v j.val j.isLt)
  anchor := A.anchor
  anchor_mem := A.anchor_mem
  anchor_slot := A.anchor_slot
  anchor_only := by
    intro e j h
    by_contra H
    simp [allocation,A.anchor_mem e,A.anchor_pick e,H] at h

#print axioms CapacityGridAnchored.toGridSlots
#print axioms CapacityGridAnchored.allocation_row
#print axioms CapacityGridAnchored.allocation_column
end CapacityGridAnchored
end FKS
