import Suite.FKSSamplingCapacityAugmentAll
import Suite.FKSSamplingCapacityMergeCharge

namespace FKS
set_option maxHeartbeats 4500000
set_option linter.unusedSectionVars false

section
variable {E R : Type} [Fintype E] [DecidableEq E] [DecidableEq R]

/-- Scalar ledger for the actual alternating walk. The count includes
the literal owner search and six further scalar operations for inspecting
and updating the partial matching and selecting the alternate group.
The unit model uses a partial-matching table with unit lookups/updates. -/
def capGridAugmentWalkCharged (order : List E) (a b : E→R) :
    ℕ→(E→Option R)→E→R→Option (E→Option R)×ℕ
  | 0,_,_,_ => (none,0)
  | fuel+1,p,e,r =>
    let s := capGridFindCharged (fun f=>decide (p f=some r)) order
    let p' := capGridTakeSlot p e r s.1
    match s.1 with
    | none => (some p',s.2+6)
    | some f =>
      let out := capGridAugmentWalkCharged order a b fuel p' f (capGridOther a b f r)
      (out.1,s.2+6+out.2)

theorem cap_grid_walk_charge_value (order : List E) (a b : E→R)
    (k : ℕ) (p : E→Option R) (e : E) (r : R) :
    (capGridAugmentWalkCharged order a b k p e r).1=capGridAugmentWalk order a b k p e r := by
  induction k generalizing p e r with
  | zero => rfl
  | succ k ih =>
    simp only [capGridAugmentWalkCharged,capGridAugmentWalk,cap_grid_find_charged_choice,capGridOwner]
    generalize H : order.find? (fun f=>decide (p f=some r)) = F
    cases F with
    | none => rfl
    | some f => exact ih _ _ _

theorem cap_grid_walk_charge_budget (order : List E) (a b : E→R)
    (k : ℕ) (p : E→Option R) (e : E) (r : R) :
    (capGridAugmentWalkCharged order a b k p e r).2≤k*(order.length+6) := by
  induction k generalizing p e r with
  | zero => simp [capGridAugmentWalkCharged]
  | succ k ih =>
    let s := capGridFindCharged (fun f=>decide (p f=some r)) order
    let p' := capGridTakeSlot p e r s.1
    have H : s.2≤order.length := cap_grid_find_charged_visits _ _
    change (match s.1 with
      | none => (some p',s.2+6)
      | some f => let out:=capGridAugmentWalkCharged order a b k p' f (capGridOther a b f r)
                  (out.1,s.2+6+out.2)).2≤(k+1)*(order.length+6)
    rw [Nat.add_mul,one_mul]
    split
    · exact (Nat.add_le_add_right H _).trans (Nat.le_add_left _ _)
    · exact (Nat.add_le_add (Nat.add_le_add_right H _)
        (ih p' _ _)).trans_eq (Nat.add_comm _ _)

def capGridAugmentOneCharged (order : List E) (a b : E→R) (k : ℕ)
    (p : E→Option R) (e : E) : Option (E→Option R)×ℕ :=
  match p e with
  | some _ => (some p,1)
  | none =>
    let s := capGridAugmentWalkCharged order a b k p e (a e)
    match s.1 with
    | some q => (some q,s.2+2)
    | none =>
      let t := capGridAugmentWalkCharged order a b k p e (b e)
      (t.1,s.2+t.2+2)

theorem cap_grid_one_charge_value (order : List E) (a b : E→R) (k : ℕ)
    (p : E→Option R) (e : E) :
    (capGridAugmentOneCharged order a b k p e).1=capGridAugmentOne order a b k p e := by
  cases he : p e with
  | some r => simp [capGridAugmentOneCharged,capGridAugmentOne,he]
  | none =>
    simp only [capGridAugmentOneCharged,capGridAugmentOne,he,cap_grid_walk_charge_value]
    cases h : capGridAugmentWalk order a b k p e (a e)
    · simp only [h,cap_grid_walk_charge_value]
    · simp only [h]

theorem cap_grid_one_charge_budget (order : List E) (a b : E→R) (k : ℕ)
    (p : E→Option R) (e : E) :
    (capGridAugmentOneCharged order a b k p e).2≤2*k*(order.length+6)+2 := by
  have H₁ := cap_grid_walk_charge_budget order a b k p e (a e)
  have H₂ := cap_grid_walk_charge_budget order a b k p e (b e)
  rw [Nat.mul_assoc,two_mul]
  cases he : p e with
  | some r =>
    simp only [capGridAugmentOneCharged,he]
    omega
  | none =>
    simp only [capGridAugmentOneCharged,he]
    cases H : (capGridAugmentWalkCharged order a b k p e (a e)).1 with
    | none => exact Nat.add_le_add_right (Nat.add_le_add H₁ H₂) _
    | some q =>
      change (capGridAugmentWalkCharged order a b k p e (a e)).2+2≤_
      omega

def capGridAugmentSweepCharged (order : List E) (a b : E→R) :
    List E→(E→Option R)→Option (E→Option R)×ℕ
  | [],p => (some p,0)
  | e::todo,p =>
    let out := capGridAugmentOneCharged order a b (Fintype.card E) p e
    match out.1 with
    | none=>(none,out.2)
    | some q =>
      let r := capGridAugmentSweepCharged order a b todo q
      (r.1,out.2+r.2)

theorem cap_grid_sweep_charge_value (order : List E) (a b : E→R) (todo : List E)
    (p : E→Option R) :
    (capGridAugmentSweepCharged order a b todo p).1=capGridAugmentSweep order a b todo p := by
  induction todo generalizing p with
  | nil => rfl
  | cons e todo ih =>
    simp only [capGridAugmentSweepCharged,capGridAugmentSweep,cap_grid_one_charge_value]
    generalize H : capGridAugmentOne order a b (Fintype.card E) p e = F
    cases F with
    | none => rfl
    | some e => exact ih _

theorem cap_grid_sweep_charge_budget (order : List E) (a b : E→R) (todo : List E)
    (p : E→Option R) :
    (capGridAugmentSweepCharged order a b todo p).2≤
      todo.length*(2*Fintype.card E*(order.length+6)+2) := by
  induction todo generalizing p with
  | nil => simp [capGridAugmentSweepCharged]
  | cons e todo ih =>
    let out := capGridAugmentOneCharged order a b (Fintype.card E) p e
    let B := 2*Fintype.card E*(order.length+6)+2
    have hOut : out.2≤B := cap_grid_one_charge_budget _ _ _ _ _ _
    change (match out.1 with
      | none=>(none,out.2)
      | some q =>
        let r := capGridAugmentSweepCharged order a b todo q
        (r.1,out.2+r.2)).2≤(todo.length+1)*B
    rw [Nat.add_mul,one_mul]
    split
    · exact hOut.trans (Nat.le_add_left _ _)
    · exact ((Nat.add_le_add hOut (ih _))).trans_eq (Nat.add_comm _ _)

theorem cap_grid_deterministic_matching_scalar_budget (order : List E) (a b : E→R)
    (hlen : order.length=Fintype.card E) :
    let m := Fintype.card E
    let run := capGridAugmentSweepCharged order a b order (fun _=>none)
    run.1=capGridDeterministicPairMatching order a b ∧
      run.2≤m*(2*m*(m+6)+2) := by
  refine ⟨cap_grid_sweep_charge_value _ _ _ _ _,?_⟩
  simpa only [hlen] using cap_grid_sweep_charge_budget order a b order (fun _=>none)

#print axioms cap_grid_deterministic_matching_scalar_budget
end
end FKS
