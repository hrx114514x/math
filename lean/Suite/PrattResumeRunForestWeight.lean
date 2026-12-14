import Suite.PrattResumeActualTV
import Suite.PrattResumePlaneTreeRuns

open scoped BigOperators
namespace Pratt
noncomputable section

variable {α : Type*}

/-- Each instruction follows a directed run from an already assigned label.
    The state stores the previously assigned endpoints, newest first. -/
structure PrattRunInstruction where
  parent : ℕ
  length : ℕ

private def labelAt (q : α) (labels : List α) (i : ℕ) : α :=
  (labels[i]?).getD q

def prattRunForestMass (S : Finset α) (W : ℕ → α → α → ℝ) (q : α) :
    List PrattRunInstruction → List α → ℝ
  | [], _ => 1
  | r::rs, labels =>
    ∑ p∈S, W r.length (labelAt q labels r.parent) p * prattRunForestMass S W q rs (p::labels)

/-- Product bound for the actual dependent nested sum.  Future runs can
    start at any previously assigned branching label and each kernel may
    depend on that exact label. No independence of residues is assumed. -/
theorem pratt_run_forest_weight (S : Finset α) (W : ℕ → α → α → ℝ)
    (C T : ℝ) (hC : 0≤C) (hT : 0≤T)
    (hW0 : ∀ n q p, 0≤W n q p)
    (hW : ∀ n q, ∑ p∈S,W n q p ≤ C^n*T)
    (rs : List PrattRunInstruction) (q : α) (labels : List α) :
    prattRunForestMass S W q rs labels ≤
      C^((rs.map PrattRunInstruction.length).sum)*T^rs.length := by
  induction rs generalizing labels with
  | nil => simp [prattRunForestMass]
  | cons r rs ih =>
    simp only [prattRunForestMass,List.map_cons,List.sum_cons,List.length_cons]
    let B := C^((rs.map PrattRunInstruction.length).sum)*T^rs.length
    have hB : 0≤B := by unfold B; positivity
    calc
      _ ≤ ∑ p∈S,W r.length (labelAt q labels r.parent) p*B := by
        apply Finset.sum_le_sum
        intro p hp
        exact mul_le_mul_of_nonneg_left (ih (p::labels)) (hW0 _ _ _)
      _ = (∑ p∈S,W r.length (labelAt q labels r.parent) p)*B := by rw [Finset.sum_mul]
      _ ≤ (C^r.length*T)*B :=
        mul_le_mul_of_nonneg_right (hW _ _) hB
      _ = _ := by rw [pow_add,pow_succ]; unfold B; ring

#print axioms pratt_run_forest_weight
end
end Pratt
