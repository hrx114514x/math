import Suite.FKSSamplingCapacityAllocate

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 4500000
set_option linter.unusedSectionVars false

/-- Value and scalar charge for the literal ascending prefix scan.
Each entry contributes its own charge and one natural addition. -/
def capGridChargedPrefix (f : ℕ→ℕ×ℕ) : ℕ→ℕ×ℕ
  | 0 => (0,0)
  | n+1 =>
    let a := capGridChargedPrefix f n
    let b := f n
    (a.1+b.1,a.2+b.2+1)

theorem cap_grid_charged_prefix_value (f : ℕ→ℕ×ℕ) (n : ℕ) :
    (capGridChargedPrefix f n).1=capacityTicketPrefix (fun i=>(f i).1) n := by
  induction n with
  | zero => simp [capGridChargedPrefix,capacityTicketPrefix]
  | succ n ih => simp only [capGridChargedPrefix,capacity_ticket_prefix_succ,ih]

theorem cap_grid_charged_prefix_cost (f : ℕ→ℕ×ℕ) (n C : ℕ)
    (H : ∀ i<n,(f i).2≤C) : (capGridChargedPrefix f n).2≤n*(C+1) := by
  induction n with
  | zero => simp [capGridChargedPrefix]
  | succ n ih =>
    have h₁ := ih (fun i hi=>H i (by omega))
    have h₂ := H n (Nat.lt_succ_self n)
    simp only [capGridChargedPrefix,Nat.succ_mul]
    omega

namespace CapacityGridAnchored
variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
variable {ed : Fin m→Finset V} {cap : V→ℕ} (A : CapacityGridAnchored ed cap)

/-- Read/query operations on the input arrays are unit operations.
A membership query can instead be charged |V| by using a list incidence
representation; the theorem's declared model uses the incidence table. -/
def assignedCellCharged (v : V) (j i : ℕ) : ℕ×ℕ :=
  if h : i<m then
    let e : Fin m := ⟨i,h⟩
    (if v∈ed e ∧ A.pick e v=some j then A.mass e else 0,4)
  else (0,1)

def assignedCharged (v : V) (j : ℕ) : ℕ×ℕ :=
  capGridChargedPrefix (A.assignedCellCharged v j) m

theorem assigned_charged_value (v : V) (j : ℕ) :
    (A.assignedCharged v j).1=capGridAssigned ed A.mass A.pick v j := by
  rw [assignedCharged,cap_grid_charged_prefix_value,capacityTicketPrefix,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro e he
  simp [assignedCellCharged,e.isLt]

theorem assigned_charged_cost (v : V) (j : ℕ) : (A.assignedCharged v j).2≤5*m := by
  have H := cap_grid_charged_prefix_cost (A.assignedCellCharged v j) m 4
    (fun _ hi=>by simp [assignedCellCharged,hi])
  simpa [assignedCharged,mul_comm] using H

def freeSlotCharged (v : V) (j : ℕ) : ℕ×ℕ :=
  let u := A.assignedCharged v j
  (A.limit v j-u.1,u.2+2)

def freeJobCharged (v : V) (i : ℕ) : ℕ×ℕ := (A.freeJob v i,4)

theorem free_slot_charged_value (v : V) (j : ℕ) :
    (A.freeSlotCharged v j).1=A.freeSlot v j := by
  simp [freeSlotCharged,freeSlot,A.assigned_charged_value]

/-- Direct non-cached evaluator for one incidence entry. In addition to
queries, the ledger charges every prefix addition and the three scalar
min/max/subtract operations for the overlap. -/
def allocationCharged (e : Fin m) (v : V) (j : ℕ) : ℕ×ℕ :=
  if v∈ed e then
    match A.pick e v with
    | some k => (if j=k then A.mass e else 0,4)
    | none =>
      let a := capGridChargedPrefix (A.freeJobCharged v) e.val
      let b := capGridChargedPrefix (A.freeJobCharged v) (e.val+1)
      let c := capGridChargedPrefix (A.freeSlotCharged v) j
      let d := capGridChargedPrefix (A.freeSlotCharged v) (j+1)
      (capGridIntersect a.1 b.1 c.1 d.1,a.2+b.2+c.2+d.2+6)
  else (0,1)

theorem allocation_charged_value (e : Fin m) (v : V) (j : ℕ) :
    (A.allocationCharged e v j).1=A.allocation e v j := by
  unfold allocationCharged allocation
  split_ifs with h
  · cases hK : A.pick e v with
    | some k => rfl
    | none =>
      simp only [cap_grid_charged_prefix_value,freeJobCharged,free_slot_charged_value,
        capGridResidualFill]
  · rfl

theorem allocation_charged_cost (e : Fin m) (v : V) (j : ℕ) (hj : j<cap v) :
    (A.allocationCharged e v j).2≤10*m+2*cap v*(5*m+3)+6 := by
  unfold allocationCharged
  split_ifs with h
  · cases hK : A.pick e v with
    | some k =>
      change 4≤10*m+2*cap v*(5*m+3)+6
      omega
    | none =>
      have Ha (i : ℕ) : (capGridChargedPrefix (A.freeJobCharged v) i).2 ≤ i*5 :=
        cap_grid_charged_prefix_cost _ _ 4 (fun _ _=>by simp [freeJobCharged])
      have Hc (i : ℕ) : (capGridChargedPrefix (A.freeSlotCharged v) i).2 ≤ i*(5*m+3) :=
        cap_grid_charged_prefix_cost _ _ (5*m+2) (fun t _=>Nat.add_le_add_right (A.assigned_charged_cost v t) _)
      have HA := (Ha e.val).trans (Nat.mul_le_mul_right 5 e.isLt.le)
      have HB := (Ha (e.val+1)).trans (Nat.mul_le_mul_right 5 e.isLt)
      have HC := (Hc j).trans (Nat.mul_le_mul_right _ hj.le)
      have HD := (Hc (j+1)).trans (Nat.mul_le_mul_right _ hj)
      have HH := Nat.add_le_add (Nat.add_le_add HA HB) (Nat.add_le_add HC HD)
      simpa only [Nat.add_assoc] using (Nat.add_le_add_right HH 6).trans_eq (by ring)
  · change 1≤10*m+2*cap v*(5*m+3)+6
    omega

#print axioms CapacityGridAnchored.allocation_charged_value
#print axioms CapacityGridAnchored.allocation_charged_cost
end CapacityGridAnchored
end FKS
