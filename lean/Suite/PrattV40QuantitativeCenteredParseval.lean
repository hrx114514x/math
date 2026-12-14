import Suite.PrattV40QuantitativeCenteredFourier
import Suite.PrattV40QuantitativeParseval

namespace QuantitativePratt
open scoped BigOperators ComplexConjugate
noncomputable section

def weightedCenteredSingle {Ω : Type*} (W : Finset Ω) (p : ℕ) [NeZero p]
    (w : Ω → ℂ) (A : Ω → ZMod p) (x : ZMod p) : ℂ :=
  ∑ ω ∈ W, w ω * centeredAtom p (A ω) x

theorem centered_single_fourier {Ω : Type*} (W : Finset Ω) 
    (p : ℕ) [NeZero p] (w : Ω → ℂ) (A : Ω → ZMod p) (a : ZMod p) :
    (∑ x : ZMod p, weightedCenteredSingle W p w A x * ZMod.stdAddChar (a*x)) =
      if a = 0 then 0 else ∑ ω ∈ W, w ω * ZMod.stdAddChar (a*A ω) := by
  classical
  simp only [weightedCenteredSingle, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, centered_atom_fourier]
  by_cases h : a = 0 <;> simp [h]

/-- Exact Parseval identity for the manuscript's single-residue discrepancy. -/
theorem centered_single_parseval {Ω : Type*} (W : Finset Ω) 
    (p : ℕ) [NeZero p] (w : Ω → ℂ) (A : Ω → ZMod p) :
    (p : ℝ) * (∑ x : ZMod p, ‖weightedCenteredSingle W p w A x‖^2) =
      ∑ a : ZMod p, if a = 0 then 0 else
        ‖∑ ω ∈ W, w ω * ZMod.stdAddChar (a*A ω)‖^2 := by
  rw [← zmod_single_parseval]
  apply Finset.sum_congr rfl
  intro a _
  rw [centered_single_fourier]
  split_ifs <;> simp

/-- Exact Parseval identity for the manuscript's double-centered cross
discrepancy. Its right side includes precisely the two nonzero frequencies. -/
theorem centered_cross_parseval {Ω : Type*} (W : Finset Ω)
    (p q : ℕ) [NeZero p] [NeZero q] (w : Ω → ℂ) (A : Ω → ZMod p) (B : Ω → ZMod q) :
    ((p*q : ℕ) : ℝ) * (∑ x : ZMod p × ZMod q, ‖weightedCenteredCross W p q w A B x.1 x.2‖^2) =
      ∑ a : ZMod p × ZMod q, if a.1 = 0 ∨ a.2 = 0 then 0 else
        ‖∑ ω ∈ W, w ω * ZMod.stdAddChar (a.1*A ω) * ZMod.stdAddChar (a.2*B ω)‖^2 := by
  rw [← zmod_pair_parseval]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type, centered_cross_pair_fourier]
  split_ifs <;> simp

#print axioms centered_single_fourier
#print axioms centered_single_parseval
#print axioms centered_cross_parseval
end
end QuantitativePratt
