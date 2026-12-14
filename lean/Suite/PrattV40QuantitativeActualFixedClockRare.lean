import Suite.PrattV40QuantitativeActualFixedClockEmbedded
import Suite.PrattV40QuantitativeActualBlockCountTails

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

/-- Uniform true-history tail for rare old-window failures in a prescribed
disjoint clock, in the original full multiplier word. -/
theorem actual_fixed_clock_rare_fraction {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (l n r h : ℕ) (start : Pratt.PrattFKLState P)
    (test : List ℕ → Prop) (d theta : ℝ)
    (hd : 0 < d) (htheta : 0 < theta) (hsmall : Real.exp (-d) ≤ theta*d/2)
    (hfit : r+n*l ≤ h)
    (hGood : ∀ b, (∑' t : SmoothHistory P hP l b,
      if test (smoothHistoryWord hP l b t) then smoothHistoryWeight hP l b t else 0) ≤
        ENNReal.ofReal (Real.exp (-2*d))) :
    (∑' t : SmoothHistory P hP h start,
      if theta*(n:ℝ) ≤ (((Finset.range n).filter (fun i => test
        (((smoothHistoryWord hP h start t).drop (r+i*l)).take l))).card:ℝ)
      then smoothHistoryWeight hP h start t else 0) ≤
        ENNReal.ofReal (Real.exp (-(theta*d/2)*n)) := by
  let k := ⌈theta*(n:ℝ)⌉₊
  refine le_trans ?_ (actual_fixed_clock_count_embedded hP l n k r h start test _ hfit ?_)
  · apply ENNReal.tsum_le_tsum
    intro t
    split_ifs with ht hu hu
    · exact le_rfl
    · exact (hu ((Nat.ceil_le).mpr ht)).elim
    · exact zero_le _
    · exact le_rfl
  · intro b
    exact actual_rare_smooth_block_count_tail hP l
      (fun q t => test (smoothHistoryWord hP l q t)) d theta hd htheta hsmall hGood
      n k b (Nat.le_ceil _)

#print axioms actual_fixed_clock_rare_fraction
end
end QuantitativePratt
