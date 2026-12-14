import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.List

namespace PPTAnchor

variable {R : Type*} [Ring R]

/-- Terms indexed by the slot where (c_j) first appears; all previous
coordinates use (a_i-c_i), all later coordinates use (a_i). -/
def slotTerms : List (R × R) → List R
  | [] => []
  | (a,c) :: l => (c * (l.map Prod.fst).prod) :: (slotTerms l).map (fun z => (a-c)*z)

/-- Pointwise coefficient identity for the manuscript's common-anchor tensor
expansion. Works for varying coordinates and preserves factor order. -/
theorem anchor_telescoping (l : List (R × R)) :
    (l.map Prod.fst).prod = (slotTerms l).sum +
      (l.map (fun ac => ac.1-ac.2)).prod := by
  induction l with
  | nil => simp [slotTerms]
  | cons h l ih =>
    obtain ⟨a,c⟩ := h
    simp only [List.map_cons, List.prod_cons, slotTerms, List.sum_cons]
    rw [show (List.map (fun z => (a-c)*z) (slotTerms l)).sum =
      (a-c)*(slotTerms l).sum by
      simpa using List.sum_map_mul_left (slotTerms l) (fun z => z) (a-c)]
    rw [add_assoc, ← mul_add, ← ih, ← add_mul]
    congr 1
    abel

/-- The exact loss powers used in the reparameterization t ↦ t^5. -/
theorem common_anchor_exponents (L : ℕ) :
    5*L+4-4 = 5*L ∧ (∀ t : R, t^(5*L) = (t^5)^L) := by
  exact ⟨by omega, fun t => (pow_mul t 5 L)⟩

#print axioms anchor_telescoping
end PPTAnchor
