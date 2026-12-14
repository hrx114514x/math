import Mathlib.Tactic
import Mathlib.Data.Finset.Sort
import Suite.PPTPencilRounded

namespace PPTIntegerInverse
open scoped BigOperators
abbrev K := Fin 15
abbrev Table := Array (Array ℤ)

def get (A : Table) (i j : ℕ) : ℤ := (A[i]?.getD #[])[j]?.getD 0

/-- Generate a candidate integer inverse and scaling by fraction-free elimination.
No correctness of this procedure is assumed; only the validated matrix
identities and strict row bounds are subsequently used. -/
def candidate (n : ℕ) (A : Table) : ℤ × Table := Id.run do
  let mut C := (Array.range n).map fun i =>
    (Array.range (2*n)).map fun j => if j<n then get A i j else if i=j-n then 1 else 0
  let mut prev : ℤ := 1
  for k in [:n] do
    if get C k k = 0 then
      let piv := (Array.range n).find? (fun i => decide (k < i) && (get C i k != 0))
      match piv with
      | none => return (0,#[])
      | some j =>
          let rowK := C[k]?.getD #[]
          let rowJ := C[j]?.getD #[]
          C := (C.set! k rowJ).set! j rowK
    let p := get C k k
    let old := C
    C := (Array.range n).map fun i =>
      if i = k then old[i]?.getD #[] else
      (Array.range (2*n)).map fun j =>
        if j=k then 0 else (p*get old i j - get old i k * get old k j) / prev
    prev := p
  return (prev,(Array.range n).map fun i => (Array.range n).map fun j => get C i (n+j))

def interp (n : ℕ) (T : Table) (s : Finset K) (h : s.card = n) : Table :=
  (List.ofFn (fun i : Fin n => T[(s.orderEmbOfFin h i).val]?.getD #[])).toArray

def Witness (n : ℕ) (A : Table) (d : ℤ) (R : Table) : Prop :=
  d ≠ 0 ∧
    (∀ i : Fin n, (n:ℤ)*(∑ k : Fin n, |get R i.val k.val|) < |d|) ∧
    (∀ i j : Fin n, (∑ k : Fin n, get R i.val k.val * get A k.val j.val) =
      if i = j then d else 0)

instance (n : ℕ) (A : Table) (d : ℤ) (R : Table) : Decidable (Witness n A d R) := by
  unfold Witness
  infer_instance

def cert (n : ℕ) (T : Table) (s : Finset K) (h : s.card = n) : Bool :=
  let A := interp n T s h
  let (d,R) := candidate n A
  decide (Witness n A d R)

def chooseCheck (n : ℕ) (T : Table) (s : Finset K) : Bool :=
  if h : s.card=n then cert n T s h else true

-- Split into buckets according to the least included label when validating, so
-- that every batch is small enough for a reproducible native compiler run.
def checkAll (n : ℕ) (T : Table) : Prop :=
  ∀ s : Finset K, chooseCheck n T s = true

theorem witnessed (n : ℕ) (T : Table) (hc : checkAll n T)
    (s : Finset K) (h : s.card = n) :
    ∃ (d : ℤ) (R : Table), Witness n (interp n T s h) d R := by
  have h' := hc s
  unfold chooseCheck at h'
  simp only [h, dite_true] at h'
  change (match candidate n (interp n T s h) with
    | (d,R) => decide (Witness n (interp n T s h) d R)) = true at h'
  cases hw : candidate n (interp n T s h) with
  | mk d R =>
    rw [hw] at h'
    exact ⟨d,R,of_decide_eq_true h'⟩

end PPTIntegerInverse
