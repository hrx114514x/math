import Suite.FranklV22YZEarlyActualJetSourceBridge
import Suite.FranklV22YZEarlyLowerNumericCell
import Suite.FranklV22YZEarlyLowerRectangleCover

namespace FranklV22YZEarlyLowerCoverage
open Real Set
open FranklV22YZIntervals
open FranklV22YZEarlyLowerSmooth (scoreProgram)
open FranklV22YZEarlyActualJetSourceBridge
open FranklV22YZEarlyActualCenter (centered)
open FranklV22YZEarlyLowerNumericCell
open FranklV22YZEarlyLowerRectangleCover
open FranklV22YZEarlyOrientationTile (recordOutputs)
open FranklV22YZEarlyDirectedFull (mid)

def centerQ (Q M : QInterval) : Option QInterval := do
  let cq := mid Q
  let cm := mid M
  let V ← runHead scoreProgram (liftSeeds (point cq) 0) (liftSeeds (point cm) 0)
  let Dq ← runHead scoreProgram (liftSeeds Q 1) (liftSeeds M 0)
  let Dm ← runHead scoreProgram (liftSeeds Q 0) (liftSeeds M 1)
  return centered V.val Dq.der Dm.der Q M cq cm

private theorem midpoint_in {Q : QInterval} {q : ℝ} (HQ : Holds Q q) :
    Holds Q ((mid Q:ℚ):ℝ) := by
  have QL : Q.lo≤Q.hi := Rat.cast_le.mp (HQ.1.trans HQ.2)
  constructor
  · exact_mod_cast (show Q.lo≤mid Q by unfold mid; linarith)
  · exact_mod_cast (show mid Q≤Q.hi by unfold mid; linarith)

theorem centerQ_sound {Q M C : QInterval} {q m : ℝ} (HQ : Holds Q q) (HM : Holds M m)
    (H : centerQ Q M=some C) : Holds C (recordOutputs q m).1 := by
  unfold centerQ at H
  cases EV : runHead scoreProgram (liftSeeds (point (mid Q)) 0) (liftSeeds (point (mid M)) 0) with
  | none => simp [EV] at H
  | some V =>
    cases EQ : runHead scoreProgram (liftSeeds Q 1) (liftSeeds M 0) with
    | none => simp [EV,EQ] at H
    | some Dq =>
      cases EM : runHead scoreProgram (liftSeeds Q 0) (liftSeeds M 1) with
      | none => simp [EV,EQ,EM] at H
      | some Dm =>
        have E : centered V.val Dq.der Dm.der Q M (mid Q) (mid M)=C := by
          simpa [EV,EQ,EM] using H
        rw [←E]
        exact actual_original_fitted_score_has_sound_centered_range Q M _ _ q m HQ HM
          (midpoint_in HQ) (midpoint_in HM) EV EQ EM

def pass := cellPass centerQ

private theorem pass_sound {Q M : QInterval} {q m : ℝ}
    (hQ : Holds Q q) (hM : Holds M m) (hmq : m≤q) (H : pass Q M=true) :
    0.6112≤m → q≤0.8524 → ExactCell q m := by
  intro m0 q1
  exact exactCell_of_checked centerQ_sound hQ hM m0 hmq ⟨by linarith,by linarith⟩ H

theorem explore_checked_to_real (fuel : ℕ)
    {Q M : QInterval} {q m : ℝ}
    (HQ : Holds Q q) (HM : Holds M m) (hM : 0.6112≤m) (hmq : m≤q) (hq : q≤0.8524)
    (H : explore pass fuel Q M=true) : ExactCell q m := by
  exact explore_sound pass (fun x y=>0.6112≤y → x≤0.8524 → ExactCell x y)
    pass_sound fuel HQ HM hmq H hM hq

theorem partition_checked_to_real (fuel depth : ℕ)
    {Q M : QInterval} {q m : ℝ}
    (HQ : Holds Q q) (HM : Holds M m) (hM : 0.6112≤m) (hmq : m≤q) (hq : q≤0.8524)
    (H : start pass fuel depth Q M=true) : ExactCell q m := by
  exact start_sound pass (fun x y=>0.6112≤y → x≤0.8524 → ExactCell x y)
    pass_sound fuel depth HQ HM hmq H hM hq

end FranklV22YZEarlyLowerCoverage
#print axioms FranklV22YZEarlyLowerCoverage.partition_checked_to_real
