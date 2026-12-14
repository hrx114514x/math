import Suite.FranklS31RowFourMixedCentered

namespace FranklS31RowFourMixedPrepartition
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
open FranklS31RowFourMixedCentered (adaptiveOuter adaptive_sound mid)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

/-- Prepartition before performing any interval calculations. The
original true centered checker runs only at the final leaves. -/
def prepartition (a b c d : ℚ) (fuel : ℕ) : ℕ → Bool
  | 0 => adaptiveOuter a b c d fuel
  | n+1 =>
      if d-c≤b-a then
        prepartition a (mid a b) c d fuel n && prepartition (mid a b) b c d fuel n
      else
        prepartition a b c (mid c d) fuel n && prepartition a b (mid c d) d fuel n

theorem prepartition_sound (fuel n : ℕ) {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (ok : prepartition a b c d fuel n=true) :
    -(0.007:ℝ)≤actualPair (3:Fin 7) q x y-exactDebit 0.2227384 := by
  have hm (a b : ℚ) (x : ℝ) (hx : x∈Icc (a:ℝ) (b:ℝ)) :
        (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
    unfold mid
    constructor <;> push_cast <;> linarith only [hx.1,hx.2]
  induction n generalizing a b c d with
  | zero => exact adaptive_sound fuel apos sep done hx hy hq ok
  | succ n ih =>
    by_cases S : d-c≤b-a
    · simp only [prepartition,if_pos S,Bool.and_eq_true] at ok
      have M := hm a b x hx
      rcases le_total x (mid a b:ℝ) with hl|hr
      · exact ih apos (M.2.trans_lt sep) done ⟨hx.1,hl⟩ hy ok.1
      · exact ih (apos.trans_le M.1) sep done ⟨hr,hx.2⟩ hy ok.2
    · simp only [prepartition,if_neg S,Bool.and_eq_true] at ok
      have M := hm c d y hy
      rcases le_total y (mid c d:ℝ) with hl|hr
      · exact ih apos sep (M.2.trans_lt done) hx ⟨hy.1,hl⟩ ok.1
      · exact ih apos (sep.trans_le M.1) done hx ⟨hr,hy.2⟩ ok.2

#print axioms prepartition_sound

theorem surrounding_certificate : prepartition 0.654 0.669 0.955 0.970 3 6=true := by native_decide

theorem actual_row_four_prepartition_surrounding {x y q : ℝ}
    (hx : x∈Icc (0.654:ℝ) 0.669) (hy : y∈Icc (0.955:ℝ) 0.970)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (3:Fin 7) q x y-exactDebit 0.2227384 := by
  have xx : x∈Icc ((0.654:ℚ):ℝ) ((0.669:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.955:ℚ):ℝ) ((0.970:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact prepartition_sound 3 6 (by norm_num) (by norm_num) (by norm_num) xx yy hq surrounding_certificate

end FranklS31RowFourMixedPrepartition
#print axioms FranklS31RowFourMixedPrepartition.actual_row_four_prepartition_surrounding
