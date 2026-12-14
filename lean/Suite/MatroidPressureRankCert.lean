import Suite.MatroidPressure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MatroidPressure
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 10000

instance : Fact (1 < 1009) := ⟨by decide⟩

/-- The row omitted in each of colors 1–5 is their last row. -/
def minorId (i : Elem) : Nat :=
  i.val + if i.val < 257 then 0 else if i.val < 385 then 1
    else if i.val < 513 then 2 else if i.val < 641 then 3 else 4

def minorList (i : Elem) : List Nat := rowsMinor[i.val]?.getD []

theorem minor_source (i : Elem) :
    minorId i < rows.size ∧ minorList i = rows[minorId i]?.getD [] := by
  revert i
  native_decide

def rowSetMinor (i : Elem) : Finset Elem :=
  ((minorList i).map fun j => (Fin.ofNat' 769 j : Elem)).toFinset

def minorMatrix (R : Type) [One R] [Zero R] : Matrix Elem Elem R :=
  fun i j => if j ∈ rowSetMinor i then 1 else 0

private def inverseNatTable : Array (Array Nat) :=
  Array.ofFn fun i : Elem =>
    let bytes := inverseBytes[i.val]?.getD ByteArray.empty
    Array.ofFn fun j : Elem => decode bytes j.val

private def invNat (i j : Elem) : Nat :=
  let row := inverseNatTable[i.val]'(by simpa [inverseNatTable] using i.isLt)
  row[j.val]'(by simpa [row, inverseNatTable] using j.isLt)

def inverse : Matrix Elem Elem F := fun i j => (invNat i j : F)

private def checkInverse : Bool :=
  (List.finRange 769).all fun i =>
    let r := rowSetMinor i
    (List.finRange 769).all fun j =>
      ((∑ e ∈ r, invNat e j) % 1009) == (if i = j then 1 else 0)

private theorem check_inverse_pass : checkInverse = true := by native_decide

theorem minor_inverse_entries (i j : Elem) :
    (∑ e ∈ rowSetMinor i, inverse e j) = if i = j then 1 else 0 := by
  have hh := List.all_eq_true.mp check_inverse_pass i (by simp)
  have hc := List.all_eq_true.mp hh j (by simp)
  have he : (∑ e ∈ rowSetMinor i, invNat e j) % 1009 = if i = j then 1 else 0 :=
    beq_iff_eq.mp hc
  rw [show (∑ e ∈ rowSetMinor i, inverse e j) = ((∑ e ∈ rowSetMinor i, invNat e j : ℕ) : F) by
    simp only [inverse, Nat.cast_sum]]
  rw [← ZMod.natCast_mod _ 1009, he]
  by_cases h : i = j <;> simp [h]

#print axioms minor_inverse_entries
end MatroidPressure
