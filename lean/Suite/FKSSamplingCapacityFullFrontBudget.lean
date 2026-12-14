import Suite.FKSSamplingCapacityAllocateCharge
import Suite.FKSSamplingCapacityBounds

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

namespace CapacityGridAnchored
variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
variable {ed : Fin m→Finset V} {cap : V→ℕ} (A : CapacityGridAnchored ed cap)

def allSlotScalarCharge : ℕ :=
  ∑ e : Fin m,∑ v∈ed e,∑ j∈Finset.range (cap v),(A.allocationCharged e v j).2

/-- Polynomial number of scalar operations for every actual residual
allocation cell after clipping. No loop ranges over scale tickets. -/
theorem all_slot_scalar_charge_polynomial (hc : ∀ v,cap v≤m) :
    A.allSlotScalarCharge ≤ Fintype.card V*m^2*(10*m+2*m*(5*m+3)+6) := by
  let B := 10*m+2*m*(5*m+3)+6
  have H (e : Fin m) (v : V) (j : ℕ) (hj : j∈Finset.range (cap v)) :
      (A.allocationCharged e v j).2≤B := by
    have H₁ := A.allocation_charged_cost e v j (Finset.mem_range.mp hj)
    have H₂ := Nat.mul_le_mul_right (5*m+3) (Nat.mul_le_mul_left 2 (hc v))
    exact H₁.trans (by unfold B; omega)
  have Q₁ (e : Fin m) (v : V) :
      (∑ j∈Finset.range (cap v),(A.allocationCharged e v j).2)≤m*B := by
    calc
      _ ≤ ∑ _∈Finset.range (cap v),B := Finset.sum_le_sum (H e v)
      _ = cap v*B := by simp [nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (hc v)
  have Q₂ (e : Fin m) :
      (∑ v∈ed e,∑ j∈Finset.range (cap v),(A.allocationCharged e v j).2)≤Fintype.card V*(m*B) := by
    calc
      _ ≤ ∑ _∈ed e,m*B := Finset.sum_le_sum (fun _ _=>Q₁ e _)
      _ = (ed e).card*(m*B) := by simp [nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  unfold allSlotScalarCharge
  calc
    _ ≤ ∑ _ : Fin m,Fintype.card V*(m*B) := Finset.sum_le_sum (fun e _=>Q₂ e)
    _ = _ := by simp [nsmul_eq_mul,B]; ring

#print axioms CapacityGridAnchored.all_slot_scalar_charge_polynomial
end CapacityGridAnchored
end FKS
