import Suite.FranklS31RowOneOuterBox
namespace FranklS31RowOneOuterBox
open Set
open FranklS31ActualSmallTail FranklS31OriginalDebitDifference
theorem adaptiveOuter_actual_sound (n : ℕ) {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556)
    (ok : adaptiveOuter a b c d n=true) :
    -(0.0018:ℝ)≤actualPair 0 q x y-exactDebit 0.1329314 := by
  have hm (a b : ℚ) (x : ℝ) (hx : x∈Icc (a:ℝ) (b:ℝ)) :
        (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
    unfold mid
    constructor <;> push_cast <;> linarith only [hx.1,hx.2]
  induction n generalizing a b c d with
  | zero => exact bothCheckedOuter_actual_sound apos sep done hx hy hq ok
  | succ n ih =>
    by_cases H : bothCheckedOuter a b c d=true
    · exact bothCheckedOuter_actual_sound apos sep done hx hy hq H
    · by_cases hsplit : d-c≤b-a
      · simp only [adaptiveOuter,if_neg H,if_pos hsplit,Bool.and_eq_true] at ok
        have M := hm a b x hx
        rcases le_total x (mid a b:ℝ) with hl|hr
        · exact ih apos (M.2.trans_lt sep) done ⟨hx.1,hl⟩ hy ok.1
        · exact ih (apos.trans_le M.1) sep done ⟨hr,hx.2⟩ hy ok.2
      · simp only [adaptiveOuter,if_neg H,if_neg hsplit,Bool.and_eq_true] at ok
        have M := hm c d y hy
        rcases le_total y (mid c d:ℝ) with hl|hr
        · exact ih apos sep (M.2.trans_lt done) hx ⟨hy.1,hl⟩ ok.1
        · exact ih apos (sep.trans_le M.1) done hx ⟨hr,hy.2⟩ ok.2
end FranklS31RowOneOuterBox
#print axioms FranklS31RowOneOuterBox.adaptiveOuter_actual_sound
