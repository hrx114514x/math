import Suite.SamplingTickets
import Mathlib.Data.List.Forall2

/-! End-to-end exact sampling arithmetic for a finite rational distribution.
This uses the fair independent trial cylinders of SamplingRejection; it
does not construct a law from fractional matching data. -/

namespace LeanSuite.SamplingRejection

theorem fair_sampler_exact_per_ticket
    (L : List ℚ) (hn : ∀ w ∈ L, 0 ≤ w) (hs : L.sum = 1)
    (i : ℕ) (hi : i < L.length) (hi' : i < (allocate L).length) :
    let A := commonDen L
    let B := roundSize A
    let C := (allocate L).get ⟨i,hi'⟩
    (∑' k : ℕ, ((B-A : ℕ) : ℝ)^k * (C:ℝ) / (B:ℝ)^(k+1)) =
      (L.get ⟨i,hi⟩ : ℝ) := by
  dsimp only
  obtain ⟨hA,_,hrel⟩ := allocate_normalized L hn hs
  rw [exact_rejection_mass _ _ _ hA (roundSize_bounds hA).1]
  have heq := hrel.get hi hi'
  simpa only [Rat.cast_div, Rat.cast_natCast] using
    congrArg (fun x : ℚ => (x : ℝ)) heq.symm

/-- With a fixed binary width per round, the expected number of fair bits
is at most twice that width. -/
theorem fair_sampler_expected_bits (A : ℕ) (hA : 0 < A) :
    ((Nat.clog 2 A : ℕ) : ℝ) *
      (∑' k : ℕ, (1-(A:ℝ)/(roundSize A:ℝ))^k) ≤ 2 * (Nat.clog 2 A : ℝ) := by
  calc
    _ ≤ (Nat.clog 2 A : ℝ)*2 :=
      mul_le_mul_of_nonneg_left (expected_rounds_le_two A hA) (by positivity)
    _ = _ := mul_comm _ _

#print axioms fair_sampler_exact_per_ticket
#print axioms fair_sampler_expected_bits
end LeanSuite.SamplingRejection
