import Suite.PrattV40QuantitativeHistorySplit

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

/-- A real run cut into successive complete windows, each starting
at the previous window's actual terminal state. -/
def SmoothBlocks (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (l : ℕ) :
    ℕ → Pratt.PrattFKLState P → Type
  | 0, _ => PUnit
  | n+1, b => Σ y : SmoothHistory P hP l b,
      SmoothBlocks P hP l n (smoothHistoryEndpoint hP l b y)

def smoothBlocksWeight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (l : ℕ) :
    (n : ℕ) → (b : Pratt.PrattFKLState P) → SmoothBlocks P hP l n b → ℝ≥0∞
  | 0, _, _ => 1
  | n+1, b, t => smoothHistoryWeight hP l b t.1 *
      smoothBlocksWeight hP l n (smoothHistoryEndpoint hP l b t.1) t.2

def smoothBlocksCount {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l : ℕ) (good : ∀ b : Pratt.PrattFKLState P, SmoothHistory P hP l b → Prop) :
    (n : ℕ) → (b : Pratt.PrattFKLState P) → SmoothBlocks P hP l n b → ℕ
  | 0, _, _ => 0
  | n+1, b, t => (if good b t.1 then 1 else 0) +
      smoothBlocksCount hP l good n (smoothHistoryEndpoint hP l b t.1) t.2

def smoothBlockLength (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => smoothBlockLength l n + l

theorem smoothBlockLength_eq (l n : ℕ) : smoothBlockLength l n = n*l := by
  induction n with
  | zero => simp [smoothBlockLength]
  | succ n ih => simp [smoothBlockLength,ih,Nat.succ_mul]

def smoothBlocksFlatten {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (l : ℕ) :
    (n : ℕ) → (b : Pratt.PrattFKLState P) → SmoothHistory P hP (smoothBlockLength l n) b ≃ SmoothBlocks P hP l n b
  | 0, _ => Equiv.refl _
  | n+1, b => (splitSmoothHistory hP (smoothBlockLength l n) l b).trans
        (Equiv.sigmaCongrRight (fun t => smoothBlocksFlatten hP l n
          (smoothHistoryEndpoint hP l b t)))

theorem smoothBlocksFlatten_weight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l n : ℕ) (b : Pratt.PrattFKLState P) (t : SmoothHistory P hP (smoothBlockLength l n) b) :
    smoothBlocksWeight hP l n b (smoothBlocksFlatten hP l n b t) =
      smoothHistoryWeight hP (smoothBlockLength l n) b t := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have hh := splitSmoothHistory_weight_mul hP (smoothBlockLength l n) l b t
    let q := splitSmoothHistory hP (smoothBlockLength l n) l b t
    change smoothHistoryWeight hP l b q.1 *
      smoothBlocksWeight hP l n (smoothHistoryEndpoint hP l b q.1)
        (smoothBlocksFlatten hP l n (smoothHistoryEndpoint hP l b q.1) q.2) = _
    rw [ih]
    exact hh.symm

#print axioms smoothBlocksFlatten_weight
end
end QuantitativePratt
