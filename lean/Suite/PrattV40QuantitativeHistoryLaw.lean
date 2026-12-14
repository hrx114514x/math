import Suite.PrattV40QuantitativeRowNormalized
import Suite.PrattV40QuantitativeKernelBridge
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

namespace QuantitativePratt
open scoped ENNReal BigOperators
noncomputable section

def SmoothChoice (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (b : Pratt.PrattFKLState P) :=
  Σ k : Pratt.prattFKLRowSupport b → ℕ,
    ↥(Pratt.prattFKLRowFiber P hP b (actualSmoothMultiplier b k))

def smoothChoiceMultiplier {P : Finset ℕ} {hP : ∀ p ∈ P, p.Prime} {b : Pratt.PrattFKLState P}
    (u : SmoothChoice P hP b) : ℕ := actualSmoothMultiplier b u.1

def smoothChoiceNext {P : Finset ℕ} {hP : ∀ p ∈ P, p.Prime} {b : Pratt.PrattFKLState P}
    (u : SmoothChoice P hP b) : Pratt.PrattFKLState P := u.2.val

def smoothChoiceWeight {P : Finset ℕ} {hP : ∀ p ∈ P, p.Prime} {b : Pratt.PrattFKLState P}
    (u : SmoothChoice P hP b) : ℝ≥0∞ := ENNReal.ofReal (1/(smoothChoiceMultiplier u : ℝ))

theorem smoothChoiceLaw_total (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (b : Pratt.PrattFKLState P) :
    (∑' u : SmoothChoice P hP b, smoothChoiceWeight u) = 1 := by
  classical
  unfold SmoothChoice
  rw [ENNReal.tsum_sigma' (f := fun u : Σ k : Pratt.prattFKLRowSupport b → ℕ,
    ↥(Pratt.prattFKLRowFiber P hP b (actualSmoothMultiplier b k)) => smoothChoiceWeight u)]
  have h (k : Pratt.prattFKLRowSupport b → ℕ) :
      (∑' a : Pratt.prattFKLRowFiber P hP b (actualSmoothMultiplier b k), smoothChoiceWeight ⟨k,a⟩) =
        ENNReal.ofReal (((Pratt.prattFKLRowFiber P hP b (actualSmoothMultiplier b k)).card : ℝ) /
          (actualSmoothMultiplier b k : ℝ)) := by
    rw [tsum_fintype]
    simp only [smoothChoiceWeight,smoothChoiceMultiplier,Finset.sum_const,Finset.card_univ,
      Fintype.card_coe,nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_one_div]
  simp_rw [h]
  exact actual_smooth_fkl_row_normalized P hP b

def SmoothHistory (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ℕ → Pratt.PrattFKLState P → Type
  | 0, _ => PUnit
  | n+1, b => Σ u : SmoothChoice P hP b, SmoothHistory P hP n (smoothChoiceNext u)

def smoothHistoryWeight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (n : ℕ) → (b : Pratt.PrattFKLState P) → SmoothHistory P hP n b → ℝ≥0∞
  | 0, _, _ => 1
  | n+1, _, t => smoothChoiceWeight t.1 * smoothHistoryWeight hP n (smoothChoiceNext t.1) t.2

/-- Genuine n-step path law of the finite smooth process, not just a
row-sum bound for its compressed transfer matrix. -/
theorem smoothHistoryLaw_total (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ)
    (b : Pratt.PrattFKLState P) :
    (∑' t : SmoothHistory P hP n b, smoothHistoryWeight hP n b t) = 1 := by
  induction n generalizing b with
  | zero => simp [SmoothHistory,smoothHistoryWeight]
  | succ n ih =>
    change (∑' t : Σ u : SmoothChoice P hP b, SmoothHistory P hP n (smoothChoiceNext u),
      smoothChoiceWeight t.1 * smoothHistoryWeight hP n (smoothChoiceNext t.1) t.2) = 1
    rw [ENNReal.tsum_sigma' (f := fun t : Σ u : SmoothChoice P hP b,
      SmoothHistory P hP n (smoothChoiceNext u) =>
        smoothChoiceWeight t.1 * smoothHistoryWeight hP n (smoothChoiceNext t.1) t.2)]
    simp only [ENNReal.tsum_mul_left,ih,mul_one]
    exact smoothChoiceLaw_total P hP b

def smoothHistoryWord {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (n : ℕ) → (b : Pratt.PrattFKLState P) → SmoothHistory P hP n b → List ℕ
  | 0, _, _ => []
  | n+1, _, t => smoothChoiceMultiplier t.1 :: smoothHistoryWord hP n (smoothChoiceNext t.1) t.2

/-- Every actual path carries exactly 1 divided by its multiplier product. -/
theorem smoothHistoryWeight_eq_reciprocal (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ)
    (b : Pratt.PrattFKLState P) (t : SmoothHistory P hP n b) :
    smoothHistoryWeight hP n b t =
      ENNReal.ofReal (1/(Pratt.wordMultiplier (smoothHistoryWord hP n b t):ℝ)) := by
  induction n generalizing b with
  | zero => simp [smoothHistoryWeight,smoothHistoryWord]
  | succ n ih =>
    change smoothChoiceWeight t.1 * smoothHistoryWeight hP n (smoothChoiceNext t.1) t.2 =
      ENNReal.ofReal (1/(Pratt.wordMultiplier (smoothChoiceMultiplier t.1 ::
        smoothHistoryWord hP n (smoothChoiceNext t.1) t.2):ℝ))
    rw [ih, Pratt.wordMultiplier_cons]
    unfold smoothChoiceWeight
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    simp only [one_div, mul_inv_rev, mul_comm]

#print axioms smoothChoiceLaw_total
#print axioms smoothHistoryLaw_total
#print axioms smoothHistoryWeight_eq_reciprocal
end
end QuantitativePratt
