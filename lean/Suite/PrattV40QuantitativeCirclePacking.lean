import Suite.PrattV40QuantitativeFrequencyPacking
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

def circleSignedOffset (x y : ℝ) : ℝ :=
  if 1/2 < y-x then y-x-1 else if y-x < -1/2 then y-x+1 else y-x

def circleOffsetShift (x y : ℝ) : ℤ :=
  if 1/2 < y-x then 1 else if y-x < -1/2 then -1 else 0

theorem circleSignedOffset_eq_sub (x y : ℝ) :
    circleSignedOffset x y = y-x-(circleOffsetShift x y : ℝ) := by
  unfold circleSignedOffset circleOffsetShift
  split_ifs <;> simp <;> ring

theorem circleSignedOffset_abs_le_half (x y : ℝ)
    (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1) : |circleSignedOffset x y| ≤ 1/2 := by
  unfold circleSignedOffset
  rw [abs_le]
  split_ifs <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem circle_near_card {I : Type*} (F : Finset I) (a : I → ℝ)
    (x δ r : ℝ) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ z : ℤ, δ ≤ |a i-a j-z|) :
    (((F.filter (fun i => |circleSignedOffset x (a i)| ≤ r)).card : ℕ):ℝ) ≤ 2*r/δ+1 := by
  classical
  have H := separated_interval_card (F.filter (fun i => |circleSignedOffset x (a i)| ≤ r))
    (fun i => circleSignedOffset x (a i)) (-r) r δ (by linarith) hδ
    (fun i hi => abs_le.mp (Finset.mem_filter.mp hi).2) (by
      intro i hi j hj hij
      have hh := hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
        (circleOffsetShift x (a i) - circleOffsetShift x (a j))
      simp only [Int.cast_sub] at hh
      convert hh using 2
      dsimp only
      rw [circleSignedOffset_eq_sub, circleSignedOffset_eq_sub]
      ring)
  convert H using 1 <;> ring

#print axioms circleSignedOffset_eq_sub
#print axioms circleSignedOffset_abs_le_half
#print axioms circle_near_card
end
end QuantitativePratt
