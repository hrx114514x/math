import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Pratt
open scoped BigOperators
noncomputable section

def finalScale (a : ℤ) : List ℤ→ℤ
  | [] => a
  | b::ls => finalScale b ls

def downwardVariation (a : ℤ) : List ℤ→ℤ
  | [] => 0
  | b::ls => max (a-b) 0+downwardVariation b ls

def totalScaleVariation (a : ℤ) : List ℤ→ℤ
  | [] => 0
  | b::ls => |a-b|+totalScaleVariation b ls

/-- Exact telescoping identity for the descending half of the variation.
    This is discrete and holds for every finite sequence of scale indices. -/
theorem scale_variation_exact (a : ℤ) (ls : List ℤ) :
    2*downwardVariation a ls = totalScaleVariation a ls + a-finalScale a ls := by
  induction ls generalizing a with
  | nil => simp [downwardVariation,totalScaleVariation,finalScale]
  | cons b ls ih =>
    simp only [downwardVariation,totalScaleVariation,finalScale]
    have H := ih b
    by_cases h : b≤a
    · rw [max_eq_left (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]
      omega
    · have h' : a≤b := by omega
      rw [max_eq_right (sub_nonpos.mpr h'),abs_of_nonpos (sub_nonpos.mpr h')]
      omega

/-- Exponent identity used to sum the geometric scale kernel. -/
theorem scale_variation_decay (a : ℤ) (ls : List ℤ) :
    (2:ℝ)^(-((downwardVariation a ls:ℤ):ℝ)/2) =
      (2:ℝ)^(-((totalScaleVariation a ls:ℤ):ℝ)/4 +
        ((finalScale a ls:ℝ)-(a:ℝ))/4) := by
  congr 1
  have H : 2*(downwardVariation a ls:ℝ) =
      (totalScaleVariation a ls:ℝ)+(a:ℝ)-(finalScale a ls:ℝ) := by exact_mod_cast scale_variation_exact a ls
  linarith only [H]

/-- One parity of the adjacent pairs covers at least half of the complete
    downward variation. Here w records the literal nonnegative pair costs. -/
theorem scale_parity_covers_half (n : ℕ) (w : ℕ→ℝ) :
    ∃ b : Bool,
      (∑ i∈Finset.range n,w i) ≤
        2*(∑ i∈(Finset.range n).filter (fun i => (i%2=0)↔b=true),w i) := by
  classical
  let A := ∑ i∈(Finset.range n).filter (fun i=>i%2=0),w i
  let B := ∑ i∈(Finset.range n).filter (fun i=>i%2≠0),w i
  have H : A+B=∑ i∈Finset.range n,w i :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rcases le_total A B with HAB|HBA
  · refine ⟨false,?_⟩
    simpa [B] using (show (∑ i∈Finset.range n,w i) ≤ 2*B by linarith only [H,HAB])
  · refine ⟨true,?_⟩
    simpa [A] using (show (∑ i∈Finset.range n,w i) ≤ 2*A by linarith only [H,HBA])

#print axioms scale_variation_exact
#print axioms scale_variation_decay
#print axioms scale_parity_covers_half
end
end Pratt
