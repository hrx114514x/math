import Suite.FKSSamplingCapacityAllocateCharge
import Suite.FKSSamplingCapacityTicketWidths
import Suite.FKSSamplingCapacityBounds

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

namespace CapacityGridAnchored

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
variable {ed : Fin m→Finset V} {cap : V→ℕ} (A : CapacityGridAnchored ed cap)

theorem assigned_partial_le (v : V) (j i : ℕ) (hi : i≤m) (hj : j<cap v) :
    (capGridChargedPrefix (A.assignedCellCharged v j) i).1≤A.scale := by
  rw [cap_grid_charged_prefix_value]
  refine (capacity_ticket_prefix_mono _ hi).trans ?_
  rw [←cap_grid_charged_prefix_value]
  change (A.assignedCharged v j).1≤A.scale
  rw [A.assigned_charged_value]
  exact (A.assigned_fits v j hj).trans (A.limit_le v j hj)

theorem free_job_cell_le (v : V) (i : ℕ) : (A.freeJobCharged v i).1≤A.scale := by
  unfold freeJobCharged freeJob
  split
  · dsimp only
    split
    · exact A.mass_le _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem free_slot_cell_le (v : V) (j : ℕ) (hj : j<cap v) : (A.freeSlotCharged v j).1≤A.scale := by
  rw [A.free_slot_charged_value]
  exact (Nat.sub_le _ _).trans (A.limit_le v j hj)

theorem free_job_prefix_le (v : V) (i : ℕ) (hi : i≤m) :
    (capGridChargedPrefix (A.freeJobCharged v) i).1≤m*A.scale := by
  rw [cap_grid_charged_prefix_value]
  exact (cap_grid_prefix_le_mul _ _ _ (fun j _=>A.free_job_cell_le v j)).trans (Nat.mul_le_mul_right _ hi)

theorem free_slot_prefix_le (v : V) (i : ℕ) (hi : i≤cap v) :
    (capGridChargedPrefix (A.freeSlotCharged v) i).1≤cap v*A.scale := by
  rw [cap_grid_charged_prefix_value]
  exact (cap_grid_prefix_le_mul _ _ _ (fun j hj=>A.free_slot_cell_le v j (hj.trans_le hi))).trans
    (Nat.mul_le_mul_right _ hi)

theorem allocation_output_le (e : Fin m) (v : V) (j : ℕ) (hj : j<cap v) :
    (A.allocationCharged e v j).1≤A.scale := by
  rw [A.allocation_charged_value]
  by_cases he : v∈ed e
  · exact (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (f:=fun f=>A.allocation f v j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ e,he⟩)).trans
      ((A.allocation_column v j hj).trans (A.limit_le v j hj))
  · simp [allocation,he]

/-- These are all four actual overlap endpoint evaluations of the
unchanged charged evaluator, not endpoints from a separately chosen
transport plan. -/
def allocationOverlapEndpoints (e : Fin m) (v : V) (j : ℕ) : Fin 4→ℕ :=
  ![(capGridChargedPrefix (A.freeJobCharged v) e.val).1,
    (capGridChargedPrefix (A.freeJobCharged v) (e.val+1)).1,
    (capGridChargedPrefix (A.freeSlotCharged v) j).1,
    (capGridChargedPrefix (A.freeSlotCharged v) (j+1)).1]

theorem allocation_overlap_endpoints_bound (e : Fin m) (v : V) (j : ℕ) (hj : j<cap v)
    (hcap : cap v≤m) (i : Fin 4) :
    A.allocationOverlapEndpoints e v j i≤m*A.scale := by
  fin_cases i
  · exact A.free_job_prefix_le v e.val e.isLt.le
  · exact A.free_job_prefix_le v (e.val+1) e.isLt
  · exact (A.free_slot_prefix_le v j hj.le).trans (Nat.mul_le_mul_right _ hcap)
  · exact (A.free_slot_prefix_le v (j+1) hj).trans (Nat.mul_le_mul_right _ hcap)

theorem allocation_overlap_intermediates (e : Fin m) (v : V) (j : ℕ) (hj : j<cap v)
    (hcap : cap v≤m) :
    let t := A.allocationOverlapEndpoints e v j
    let lo := max (t 0) (t 2)
    let hi := min (t 1) (t 3)
    (∀ i,Nat.clog 2 (t i)≤Nat.clog 2 m+Nat.clog 2 A.scale) ∧
    Nat.clog 2 lo≤Nat.clog 2 m+Nat.clog 2 A.scale ∧
    Nat.clog 2 hi≤Nat.clog 2 m+Nat.clog 2 A.scale ∧
    Nat.clog 2 (hi-lo)≤Nat.clog 2 m+Nat.clog 2 A.scale ∧
    Nat.clog 2 (A.allocationCharged e v j).1≤Nat.clog 2 A.scale := by
  intro t lo hi
  have H (i : Fin 4) := A.allocation_overlap_endpoints_bound e v j hj hcap i
  have hlo : lo≤m*A.scale := max_le (H _) (H _)
  have hhi : hi≤m*A.scale := (min_le_left _ _).trans (H _)
  exact ⟨fun i=>cap_grid_clog_mul_budget _ _ _ (H i),cap_grid_clog_mul_budget _ _ _ hlo,
    cap_grid_clog_mul_budget _ _ _ hhi,cap_grid_clog_mul_budget _ _ _ ((Nat.sub_le _ _).trans hhi),
    Nat.clog_mono_right _ (A.allocation_output_le e v j hj)⟩

theorem allocation_overlap_is_actual (e : Fin m) (v : V) (j : ℕ) (hv : v∈ed e)
    (hn : A.pick e v=none) :
    (A.allocationCharged e v j).1=
      min (A.allocationOverlapEndpoints e v j 1) (A.allocationOverlapEndpoints e v j 3)-
      max (A.allocationOverlapEndpoints e v j 0) (A.allocationOverlapEndpoints e v j 2) := by
  simp only [allocationCharged,hv,if_true,hn,allocationOverlapEndpoints,capGridIntersect]
  rfl

#print axioms allocation_overlap_intermediates
#print axioms allocation_overlap_is_actual
end CapacityGridAnchored
end FKS
