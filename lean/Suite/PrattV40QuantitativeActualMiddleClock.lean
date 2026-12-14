import Suite.PrattV40QuantitativeActualBlockCountTails
import Suite.PrattV40QuantitativeCountableWindow

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

def actualClockWindowEvent {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l : ℕ) (good : ∀ b : Pratt.PrattFKLState P, SmoothHistory P hP l b → Prop)
    (n k : ℕ) (b : Pratt.PrattFKLState P)
    (t : SmoothHistory P hP (smoothBlockLength l n) b) : Prop :=
  k ≤ smoothBlocksCount hP l good n b (smoothBlocksFlatten hP l n b t)

theorem actualClockWindowEvent_mass_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l : ℕ) (good : ∀ b : Pratt.PrattFKLState P, SmoothHistory P hP l b → Prop)
    (n k : ℕ) (b : Pratt.PrattFKLState P) :
    (∑' t : SmoothHistory P hP (smoothBlockLength l n) b,
      if actualClockWindowEvent hP l good n k b t
      then smoothHistoryWeight hP (smoothBlockLength l n) b t else 0) =
        actualBlockCountEventMass hP l good n k b := by
  unfold actualBlockCountEventMass
  let f : SmoothBlocks P hP l n b → ℝ≥0∞ := fun z =>
    if k ≤ smoothBlocksCount hP l good n b z then smoothBlocksWeight hP l n b z else 0
  rw [← (smoothBlocksFlatten hP l n b).tsum_eq f]
  apply tsum_congr
  intro t
  dsimp [f,actualClockWindowEvent]
  rw [smoothBlocksFlatten_weight]
  by_cases ht : k ≤ smoothBlocksCount hP l good n b (smoothBlocksFlatten hP l n b t)
  · simp only [if_pos ht]
  · simp only [if_neg ht]

/-- A disjoint clock of complete windows selected inside an otherwise
arbitrary actual run, with arbitrary discardable initial/final steps. -/
theorem actual_middle_clock_uniform {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (l : ℕ) (good : ∀ b : Pratt.PrattFKLState P, SmoothHistory P hP l b → Prop)
    (n k a d : ℕ) (b : Pratt.PrattFKLState P) (β : ℝ≥0∞)
    (h : ∀ c, actualBlockCountEventMass hP l good n k c ≤ β) :
    let L := smoothBlockLength l n
    (∑' t : SmoothHistory P hP (d+(L+a)) b,
      let e := (splitSmoothHistory hP d (L+a) b t).1
      let p := splitSmoothHistory hP L a b e
      if actualClockWindowEvent hP l good n k (smoothHistoryEndpoint hP a b p.1) p.2
      then smoothHistoryWeight hP (d+(L+a)) b t else 0) ≤ β := by
  intro L
  apply actual_history_middle_countable_event hP a L d b (actualClockWindowEvent hP l good n k) β
  intro c
  rw [actualClockWindowEvent_mass_eq]
  exact h c

#print axioms actualClockWindowEvent_mass_eq
#print axioms actual_middle_clock_uniform
end
end QuantitativePratt

