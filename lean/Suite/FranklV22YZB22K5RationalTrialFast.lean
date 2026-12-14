import Suite.FranklV22YZFastJet
import Suite.FranklV22YZB22K5RationalTrialCover

namespace FranklV22YZB22K5RationalTrialFast
open Set Real
open FranklV22YZIntervals (QInterval Holds)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB22K5RationalTrial (FE literal genuine_rational_trial)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZFastJet (fastCentered fastCentered_sound)
set_option maxHeartbeats 1400000

def pass (v : ℚ) (P Q : QInterval) : Bool :=
  if 0<v ∧ v<1 then
    match fastCentered (FE v) P Q with
    | none => false
    | some J => decide (0<J.lo)
  else false

theorem pass_sound {v : ℚ} {P Q : QInterval} {p q : ℝ}
    (HP : Holds P p) (HQ : Holds Q q) (PR : p∈Ioo (0:ℝ) 1)
    (QR : q∈Icc (0.700:ℝ) 0.800) (OK : pass v P Q=true) :
    GH5 q p<G sourceS q p := by
  unfold pass at OK
  split at OK
  · next V =>
    cases H : fastCentered (FE v) P Q with
    | none => simp [H] at OK
    | some J =>
      rw [H,decide_eq_true_eq] at OK
      have positive := (Rat.cast_pos.mpr OK).trans_le (fastCentered_sound (FE v) P Q H HP HQ).1
      rw [literal QR PR.2] at positive
      exact genuine_rational_trial QR PR ⟨by exact_mod_cast V.1,by exact_mod_cast V.2⟩ positive
  · contradiction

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

end FranklV22YZB22K5RationalTrialFast
#print axioms FranklV22YZB22K5RationalTrialFast.exact_cover
