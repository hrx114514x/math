import Suite.FranklV22YZB22K5RationalTrial

namespace FranklV22YZB22K5RationalTrialCover
open Set Real
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB22K5RationalTrial (pass pass_sound)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

def cell (L : List ℚ) (P Q : QInterval) : Bool := L.any (fun v=>pass v P Q)

def cover (L : List ℚ) : ℕ→QInterval→QInterval→Bool
  | 0,P,Q=>cell L P Q
  | n+1,P,Q=>cell L P Q ||
    if P.hi-P.lo≤Q.hi-Q.lo then cover L n P (left Q) && cover L n P (right Q)
    else cover L n (left P) Q && cover L n (right P) Q

theorem cell_sound {L : List ℚ} {P Q : QInterval} {p q : ℝ}
    (HP : Holds P p) (HQ : Holds Q q) (PR : p∈Ioo (0:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (H : cell L P Q=true) :
    GH5 q p<G sourceS q p := by
  obtain ⟨v,_,V⟩ := List.any_eq_true.mp H
  exact pass_sound HP HQ PR QR V

theorem exact_cover (L : List ℚ) (n : ℕ) {P Q : QInterval} {p q : ℝ}
    (HP : Holds P p) (HQ : Holds Q q) (PR : p∈Ioo (0:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (H : cover L n P Q=true) :
    GH5 q p<G sourceS q p := by
  induction n generalizing P Q with
  | zero => exact cell_sound HP HQ PR QR H
  | succ n ih =>
    rw [cover] at H
    rcases Bool.or_eq_true_iff.mp H with A|B
    · exact cell_sound HP HQ PR QR A
    split at B
    · obtain ⟨A,C⟩ := Bool.and_eq_true_iff.mp B
      rcases box_cases HQ with X|X
      · exact ih HP X A
      · exact ih HP X C
    · obtain ⟨A,C⟩ := Bool.and_eq_true_iff.mp B
      rcases box_cases HP with X|X
      · exact ih X HQ A
      · exact ih X HQ C

end FranklV22YZB22K5RationalTrialCover
#print axioms FranklV22YZB22K5RationalTrialCover.exact_cover
