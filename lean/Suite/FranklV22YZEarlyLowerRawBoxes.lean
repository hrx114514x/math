import Suite.FranklV22YZEarlyOrientationTile

namespace FranklV22YZEarlyLowerRawBoxes
open FranklV22YZIntervals
open FranklV22YZEarlyOrientationTile
set_option maxRecDepth 5000

open Lean Meta in
elab "box_lookup%" : term =>
  mkConstWithFreshMVarLevels (Name.str (Name.str (Name.num `_private.Suite.FranklV22YZEarlyOrientationTile 0)
    "FranklV22YZEarlyOrientationTile") "getOr")

private theorem at_ok {as : List QInterval} {xs : List ℝ} (P : List.Forall₂ Holds as xs) (i : ℕ) :
    Holds (box_lookup% (point 0) as i) (box_lookup% (0:ℝ) xs i) := by
  induction P generalizing i with
  | nil =>
    change Holds (point 0) (0:ℝ)
    simpa only [Rat.cast_zero] using (point_ok (0:ℚ))
  | cons H T ih =>
    cases i with
    | zero => exact H
    | succ j => exact ih j

def rawBoxes (Q M : QInterval) : Option (QInterval×QInterval×QInterval×QInterval×QInterval) :=
  (runQ Q M originalOrientationInstructions []).map fun z =>
    ⟨box_lookup% (point 0) z 1,box_lookup% (point 0) z 0,box_lookup% (point 0) z 99,
     box_lookup% (point 0) z 82,box_lookup% (point 0) z 158⟩

theorem rawBoxes_sound {Q M : QInterval} {q m : ℝ}
    {R : QInterval×QInterval×QInterval×QInterval×QInterval}
    (HQ : Holds Q q) (HM : Holds M m) (H : rawBoxes Q M=some R) :
    let v := recordOutputs q m
    Holds R.1 v.1 ∧ Holds R.2.1 v.2.1 ∧ Holds R.2.2.1 v.2.2.1 ∧
    Holds R.2.2.2.1 v.2.2.2.1 ∧ Holds R.2.2.2.2 v.2.2.2.2.2.2 := by
  unfold rawBoxes at H
  cases E : runQ Q M originalOrientationInstructions [] with
  | none => simp [E] at H
  | some xs =>
    rw [E] at H
    have K := run_ok originalOrientationInstructions HQ HM List.Forall₂.nil E
    have V : (⟨box_lookup% (point 0) xs 1,box_lookup% (point 0) xs 0,
         box_lookup% (point 0) xs 99,box_lookup% (point 0) xs 82,
         box_lookup% (point 0) xs 158⟩ : QInterval×QInterval×QInterval×QInterval×QInterval)=R :=
      Option.some.inj H
    rw [←V]
    exact ⟨at_ok K 1,at_ok K 0,at_ok K 99,at_ok K 82,at_ok K 158⟩

end FranklV22YZEarlyLowerRawBoxes
#print axioms FranklV22YZEarlyLowerRawBoxes.rawBoxes_sound
