import Suite.FranklV22YZLateFastAxisCachedCenterRows
import Suite.FranklV22YZLateAllowance136ActualCompact

namespace FranklV22YZLateFastHybridCompactCover
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFastAxisCachedCenterRows
open FranklV22YZLateFastActualCompactCenterRows (rowPairCenter rowPairCenter_sound score)
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateActualBivariateRateCenter (actual_two_rate_value_eq)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)

def fastCell (r : Row) (B : RowI) (Q AQ X Y : QInterval) (margin : ℚ) (ax ay : AxisBoth) : Bool :=
  (match pairRowAt r B Q X Y with
  | some l=>decide (margin<l)
  | none=>false) ||
  (match cachedRowPairCenter B AQ X Y ax ay with
  | some l=>decide (margin<l)
  | none=>false)

def fastCover (r : Row) (B : RowI) (Q AQ : QInterval) (margin : ℚ) :
    ℕ→QInterval→QInterval→AxisBoth→AxisBoth→Bool
  | 0,X,Y,ax,ay=>fastCell r B Q AQ X Y margin ax ay
  | n+1,X,Y,ax,ay=>fastCell r B Q AQ X Y margin ax ay ||
    if Y.hi-Y.lo≤X.hi-X.lo then
      fastCover r B Q AQ margin n (left X) Y (mkAxisBoth r B (left X)) ay &&
      fastCover r B Q AQ margin n (right X) Y (mkAxisBoth r B (right X)) ay
    else fastCover r B Q AQ margin n X (left Y) ax (mkAxisBoth r B (left Y)) &&
      fastCover r B Q AQ margin n X (right Y) ax (mkAxisBoth r B (right Y))

def fastBand (r : Row) (Q X Y : QInterval) (m : ℚ) (n : ℕ) : Bool :=
  match rowIntervals r,fastA0Box Q with
  | some B,some AQ=>fastCover r B Q AQ m n X Y (mkAxisBoth r B X) (mkAxisBoth r B Y)
  | _,_=>false

noncomputable def genuinePaidPair (r : Row) (x y w : ℝ) :=
  twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
    (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
    (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w

set_option maxRecDepth 12000 in
theorem fastCell_sound {r : Row} {B : RowI} {Q AQ X Y : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (I : rowIntervals r=some B) (HQ : Holds Q q) (QA : Holds AQ (A0 q))
    (HX : Holds X x) (HY : Holds Y y) (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (D : A0 x≠A0 y) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : fastCell r B Q AQ X Y margin (mkAxisBoth r B X) (mkAxisBoth r B Y)=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  unfold fastCell at H
  rw [cachedRowPairCenter_eq] at H
  rcases Bool.or_eq_true_iff.mp H with R|L
  · have RG : pairRow r Q X Y=pairRowAt r B Q X Y := by unfold pairRow; rw [I] <;> rfl
    have S : rowCellPositive r Q X Y margin=true := by
      unfold rowCellPositive
      rw [RG]
      cases J : pairRowAt r B Q X Y <;> simpa only [J] using R
    exact paid_actual_from_checked_cell M A HQ HX HY X0 Y0 W Fit S
  · cases E : rowPairCenter r B AQ X Y with
    | none=>simp [E] at L
    | some l=>
      rw [E] at L
      have P : margin<l := of_decide_eq_true L
      have T := rowPairCenter_sound M I QA HX HY E
      unfold genuinePaidPair
      rw [actual_two_rate_value_eq D Fit]
      exact (Rat.cast_lt.mpr P).trans_le T

theorem fastCover_sound (n : ℕ) {r : Row} {B : RowI} {Q AQ X Y : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (I : rowIntervals r=some B) (HQ : Holds Q q) (QA : Holds AQ (A0 q))
    (HX : Holds X x) (HY : Holds Y y) (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (D : A0 x≠A0 y) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : fastCover r B Q AQ margin n X Y (mkAxisBoth r B X) (mkAxisBoth r B Y)=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  induction n generalizing X Y with
  | zero =>exact fastCell_sound M A I HQ QA HX HY X0 Y0 W D Fit H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with L|R
    · exact fastCell_sound M A I HQ QA HX HY X0 Y0 W D Fit L
    · split at R
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
        rcases box_cases HX with P|P
        · exact ih P HY T
        · exact ih P HY U
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
        rcases box_cases HY with P|P
        · exact ih HX P T
        · exact ih HX P U

theorem fastBand_sound (n : ℕ) {r : Row} {Q X Y : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (D : A0 x≠A0 y) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : fastBand r Q X Y margin n=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  unfold fastBand at H
  split at H
  · next B AQ eb ea =>
    exact fastCover_sound n M A eb HQ (fastA0Box_sound HQ ea) HX HY X0 Y0 W D Fit H
  · contradiction

end FranklV22YZLateFastHybridCompactCover
#print axioms FranklV22YZLateFastHybridCompactCover.fastBand_sound
