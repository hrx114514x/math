import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace PPTRank

private def tri (m : ℕ) : ℕ := (m+1).choose 2

private theorem tri_succ (m : ℕ) : tri (m+1) = tri m + (m+1) := by
  unfold tri
  simpa only [Nat.choose_one_right, Nat.succ_eq_add_one, add_comm, add_left_comm, add_assoc] using (Nat.choose_succ_succ (m+1) 1)

/-- Exact arithmetic of the Hilbert function of a signed-maximal-minor
presentation in three variables. If the degree pieces have the expected
dimensions, the codimension-two quotient has constant defect choose(q+1,2).
No local/global multiplicity identification is assumed here. -/
theorem determinantal_hilbert_defect_arithmetic (q d : ℕ) :
    (d+q+2).choose 2 + q * (d+1).choose 2 =
      (q+1) * (d+2).choose 2 + (q+1).choose 2 := by
  change tri (d+q+1) + q * tri d = (q+1) * tri (d+1) + tri q
  induction d with
  | zero =>
    simp only [zero_add,tri_succ q]
    have h0 : tri 0 = 0 := by decide
    have h1 : tri (0+1) = 1 := by decide
    rw [h0,h1]
    omega
  | succ d ih =>
    rw [show d.succ+q+1 = (d+q+1)+1 by omega,tri_succ (d+q+1),
      tri_succ d,tri_succ (d+1)]
    nlinarith

#print axioms determinantal_hilbert_defect_arithmetic
end PPTRank
