import Suite.FranklV22YZLateActualCompactCenterRows
import Suite.FranklV22YZLateAllowance136ActualCompact
import Suite.FranklV22YZLateAllowance136OriginalSingletons
import Suite.FranklV22YZLateActualBivariateRateCenter

namespace FranklV22YZLateAllowance136ActualMiddleCompact
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateActualCompactCenterRows (rowPairCenter rowPairCenter_sound score)
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAtomBox (A0Box A0Box_sound)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateActualBivariateRateCenter (actual_two_rate_value_eq)

def midX : QInterval := ⟨0.66,0.72⟩
def midY : QInterval := ⟨0.90,0.94⟩
def cellOK (r : Row) (B : RowI) (Q AQ X Y : QInterval) (margin : ℚ) : Bool :=
  (match rowPairCenter r B AQ X Y with
  | some l=>decide (margin<l)
  | none=>false) ||
  (match pairRowAt r B Q X Y with
  | some l=>decide (margin<l)
  | none=>false)

def compactCover (r : Row) (B : RowI) (Q AQ : QInterval) (margin : ℚ) : ℕ→QInterval→QInterval→Bool
  | 0,X,Y=>cellOK r B Q AQ X Y margin
  | n+1,X,Y=>cellOK r B Q AQ X Y margin ||
    if Y.hi-Y.lo≤X.hi-X.lo then
      compactCover r B Q AQ margin n (left X) Y &&
      compactCover r B Q AQ margin n (right X) Y
    else compactCover r B Q AQ margin n X (left Y) &&
      compactCover r B Q AQ margin n X (right Y)

def middleBand (r : Row) (Q : QInterval) (m : ℚ) (n : ℕ) : Bool :=
  match rowIntervals r,A0Box Q with
  | some B,some AQ=>compactCover r B Q AQ m n midX midY
  | _,_=>false


noncomputable def genuinePaidPair (r : Row) (x y w : ℝ) :=
  twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
    (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
    (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w

set_option maxRecDepth 15000 in
theorem cellOK_sound {r : Row} {B : RowI} {Q AQ X Y : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (I : rowIntervals r=some B) (HQ : Holds Q q) (QA : Holds AQ (A0 q))
    (HX : Holds X x) (HY : Holds Y y) (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (D : A0 x≠A0 y) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : cellOK r B Q AQ X Y margin=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  unfold cellOK at H
  rcases Bool.or_eq_true_iff.mp H with L|R
  · cases E : rowPairCenter r B AQ X Y with
    | none=>simp [E] at L
    | some l=>
      rw [E] at L
      have P : margin<l := of_decide_eq_true L
      have T := rowPairCenter_sound M I QA HX HY E
      unfold genuinePaidPair
      rw [actual_two_rate_value_eq D Fit]
      exact (Rat.cast_lt.mpr P).trans_le T
  · have RG : pairRow r Q X Y=pairRowAt r B Q X Y := by unfold pairRow; rw [I] <;> rfl
    have S : rowCellPositive r Q X Y margin=true := by
      unfold rowCellPositive
      rw [RG]
      cases J : pairRowAt r B Q X Y <;> simpa only [J] using R
    exact paid_actual_from_checked_cell M A HQ HX HY X0 Y0 W Fit S

theorem compactCover_sound (n : ℕ) {r : Row} {B : RowI} {Q AQ X Y : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (I : rowIntervals r=some B) (HQ : Holds Q q) (QA : Holds AQ (A0 q))
    (HX : Holds X x) (HY : Holds Y y) (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (D : A0 x≠A0 y) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : compactCover r B Q AQ margin n X Y=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  induction n generalizing X Y with
  | zero =>exact cellOK_sound M A I HQ QA HX HY X0 Y0 W D Fit H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with L|R
    · exact cellOK_sound M A I HQ QA HX HY X0 Y0 W D Fit L
    · split at R
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
        rcases box_cases HX with P|P
        · exact ih P HY T
        · exact ih P HY U
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
        rcases box_cases HY with P|P
        · exact ih HX P T
        · exact ih HX P U

theorem middleBand_sound (n : ℕ) {r : Row} {Q : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (HQ : Holds Q q) (HX : Holds midX x) (HY : Holds midY y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (D : A0 x≠A0 y) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : middleBand r Q margin n=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  unfold middleBand at H
  split at H
  · next B AQ eb ea =>
    exact compactCover_sound n M A eb HQ (A0Box_sound HQ ea) HX HY X0 Y0 W D Fit H
  · contradiction
end FranklV22YZLateAllowance136ActualMiddleCompact
#print axioms FranklV22YZLateAllowance136ActualMiddleCompact.compactCover_sound
#print axioms FranklV22YZLateAllowance136ActualMiddleCompact.middleBand_sound
