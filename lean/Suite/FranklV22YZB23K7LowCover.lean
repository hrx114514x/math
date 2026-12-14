import Suite.FranklV22YZB23K7ActualLowBlock
import Suite.FranklV22YZEarlyDirectedFull
namespace FranklV22YZB23K7LowCover
open Set
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZB23K7ActualLowBlock (pass pass_sound)
open FranklV22YZB23K6CommonCurvature (U)
open FranklV22YZB23K6Reciprocal (R)
open FranklV22YZB23K6ActualQuotient (V w)
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)

def cover : ℕ→QInterval→QInterval→Bool
  | 0,X,Q => pass X Q
  | n+1,X,Q => pass X Q ||
    if 2*(X.hi-X.lo)≤Q.hi-Q.lo then cover n X (left Q) && cover n X (right Q)
    else cover n (left X) Q && cover n (right X) Q

theorem cover_sound (n : ℕ) {X Q : QInterval} {x q : ℝ}
    (XH : Holds X x) (QH : Holds Q q) (QR : q∈Icc (0.629:ℝ) 0.700)
    (XP : 0<x) (XQ : x≤q) (OK : cover n X Q=true) :
    (0.000000047323:ℝ)<S2 sourceS q/sourceS^2-0.000010*w q+
      U q x-w q*V q x/R q x+0.000010*R q x := by
  induction n generalizing X Q with
  | zero => exact pass_sound XH QH QR XP XQ OK
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp OK with A|A
    · exact pass_sound XH QH QR XP XQ A
    by_cases B : 2*(X.hi-X.lo)≤Q.hi-Q.lo
    · rw [if_pos B] at A
      obtain ⟨C,D⟩ := Bool.and_eq_true_iff.mp A
      rcases box_cases QH with E|E
      · exact ih XH E C
      · exact ih XH E D
    · rw [if_neg B] at A
      obtain ⟨C,D⟩ := Bool.and_eq_true_iff.mp A
      rcases box_cases XH with E|E
      · exact ih E QH C
      · exact ih E QH D
end FranklV22YZB23K7LowCover
#print axioms FranklV22YZB23K7LowCover.cover_sound

