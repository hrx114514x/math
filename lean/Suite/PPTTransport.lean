import Mathlib.Tactic

open scoped BigOperators
namespace PPTTransport

variable {R : Type*} [Ring R] {m : ℕ}

/-- Scalar transport coefficients for the trace-preserving/unital completion. -/
def flow (dim : Fin (m+1) → R) (g : R) (i j : Fin (m+1)) : R :=
  (if i = j then dim i - g else 0) +
    (if i = Fin.last m ∧ j = 0 then g else 0)

theorem row_sum (dim : Fin (m+1) → R) (g : R) (i : Fin (m+1)) :
    (∑ j, flow dim g i j) = if i = Fin.last m then dim i else dim i-g := by
  simp only [flow, Finset.sum_add_distrib]
  by_cases h : i = Fin.last m <;> simp [h]

theorem col_sum (dim : Fin (m+1) → R) (g : R) (j : Fin (m+1)) :
    (∑ i, flow dim g i j) = if j = 0 then dim j else dim j-g := by
  simp only [flow, Finset.sum_add_distrib]
  by_cases h : j = 0 <;> simp [h]

theorem support (dim : Fin (m+1) → R) (g : R) (i j : Fin (m+1))
    (h : i ≠ j) (h' : ¬(i = Fin.last m ∧ j = 0)) :
    flow dim g i j = 0 := by simp [flow,h,h']

theorem flow_nonneg {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    (dim : Fin (m+1) → R) (g : R) (hg : 0 ≤ g) (hd : ∀ i, g ≤ dim i)
    (i j : Fin (m+1)) : 0 ≤ flow dim g i j := by
  unfold flow
  apply add_nonneg <;> split_ifs
  · exact sub_nonneg.mpr (hd _)
  · exact le_rfl
  · exact hg
  · exact le_rfl

#print axioms row_sum
#print axioms col_sum
end PPTTransport
