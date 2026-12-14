import Suite.FKSSamplingCapacityBounds

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 3000000

namespace CapacityGridSlotInput

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
variable {ed : Fin m→Finset V} {cap : V→ℕ} (A : CapacityGridSlotInput ed cap)

/-- Charge the actual scans producing each incidence of each piece.
The common-cut book is assumed cached. No scan visits grid tickets
or iterates over empty unused capacity. -/
def incidenceScalarCharge : ℕ :=
  ∑ p : A.Piece, ∑ v∈ed p.1,
    4*(capacityTicketScan (A.entry p.1 v) p.2.val (cap v) 0 0).2

theorem incidence_scalar_charge_polynomial (hcap : ∀ v,cap v≤m) :
    A.incidenceScalarCharge ≤ (Fintype.card V*m^2)*(Fintype.card V*(4*m)) := by
  have hP : Fintype.card A.Piece≤Fintype.card V*m^2 := by
    simpa only [Fintype.card_fin] using
      A.exact_piece_polynomial (by simpa only [Fintype.card_fin] using hcap)
  have hV (p : A.Piece) :
      (∑ v∈ed p.1,4*(capacityTicketScan (A.entry p.1 v) p.2.val (cap v) 0 0).2)≤
        Fintype.card V*(4*m) := by
    calc
      _ ≤ ∑ _∈ed p.1,4*m := by
        apply Finset.sum_le_sum
        intro v _
        exact (capacity_ticket_scan_scalar_budget _ _ _ _ _).trans (Nat.mul_le_mul_left _ (hcap v))
      _ = (ed p.1).card*(4*m) := by simp [nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  unfold incidenceScalarCharge
  calc
    _ ≤ ∑ _ : A.Piece,Fintype.card V*(4*m) := Finset.sum_le_sum (fun p _=>hV p)
    _ = Fintype.card A.Piece*(Fintype.card V*(4*m)) := by simp [nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hP

#print axioms incidence_scalar_charge_polynomial
end CapacityGridSlotInput
end FKS
