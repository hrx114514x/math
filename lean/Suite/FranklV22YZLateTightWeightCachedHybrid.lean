import Suite.FranklV22YZLateTightWeightRawCached
import Suite.FranklV22YZLateFastHybridFaceCover

namespace FranklV22YZLateTightWeightCachedHybrid
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateFastCompactCover (fastCell fastCell_sound)
open FranklV22YZLateFastHybridFaceCover (xFaceCell)
open FranklV22YZLateFastCertifiedFace (xFaceLower xFaceLower_sound)
open FranklV22YZLateFastActualCompactCenterRows (score)
open FranklV22YZLateActualBivariateRateCenter (actual_two_rate_value_eq)
open FranklV22YZLateTightWeightRawCached (rawPair rawPair_eq)
open FranklV22YZEarlyDirectedFull (left right box_cases)

structure Axis where
  raw : FranklV22YZLateTightWeightRawCached.Axis
  center : FranklV22YZLateFastAxisCachedCenterRows.AxisBoth

def mkAxis (r : Row) (B : RowI) (X : QInterval) : Axis :=
  ⟨FranklV22YZLateTightWeightRawCached.mkAxis r B X,FranklV22YZLateFastAxisCachedCenterRows.mkAxisBoth r B X⟩

def rawCell (B : RowI) (AQ : QInterval) (X Y : QInterval) (margin : ℚ) (ax ay : Axis) : Bool :=
  match rawPair B (some AQ) X Y ax.raw ay.raw with
  | some u=>decide (margin<u)
  | none=>false

def cell (r : Row) (B : RowI) (Q AQ X Y : QInterval) (margin : ℚ) (ax ay : Axis) : Bool :=
  fastCell r B Q AQ X Y margin ax.center ay.center ||
    rawCell B AQ X Y margin ax ay ||
    xFaceCell r B AQ X Y margin ax.center ay.center

def cover (r : Row) (B : RowI) (Q AQ : QInterval) (margin : ℚ) :
    ℕ→QInterval→QInterval→Axis→Axis→Bool
  | 0,X,Y,ax,ay=>cell r B Q AQ X Y margin ax ay
  | n+1,X,Y,ax,ay=>cell r B Q AQ X Y margin ax ay ||
    if Y.hi-Y.lo≤X.hi-X.lo then
      cover r B Q AQ margin n (left X) Y (mkAxis r B (left X)) ay &&
      cover r B Q AQ margin n (right X) Y (mkAxis r B (right X)) ay
    else cover r B Q AQ margin n X (left Y) ax (mkAxis r B (left Y)) &&
      cover r B Q AQ margin n X (right Y) ax (mkAxis r B (right Y))

def band (r : Row) (Q X Y : QInterval) (m : ℚ) (n : ℕ) : Bool :=
  match rowIntervals r,fastA0Box Q with
  | some B,some AQ=>cover r B Q AQ m n X Y (mkAxis r B X) (mkAxis r B Y)
  | _,_=>false

theorem rawCell_sound {r : Row} {B : RowI} {Q AQ X Y : QInterval}
    {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (MR : rowIntervals r=some B) (HQ : Holds Q q) (AQ0 : fastA0Box Q=some AQ)
    (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : rawCell B AQ X Y margin (mkAxis r B X) (mkAxis r B Y)=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  unfold rawCell at H
  change (match rawPair B (some AQ) X Y (FranklV22YZLateTightWeightRawCached.mkAxis r B X)
      (FranklV22YZLateTightWeightRawCached.mkAxis r B Y) with
    | some u=>decide (margin<u) | none=>false)=true at H
  rw [←AQ0,rawPair_eq] at H
  apply FranklV22YZLateTightWeightRawPaidPair.paid_actual_from_checked_cell M A HQ HX HY X0 Y0 W Fit
  unfold FranklV22YZLateTightWeightRawPaidPair.rowCellPositive FranklV22YZLateTightWeightRawPaidPair.pairRow
  rw [MR]
  cases E : FranklV22YZLateTightWeightRawPaidPair.pairRowAt r B Q X Y <;> simpa [E,Bind.bind,Option.bind] using H

theorem cell_sound {r : Row} {B : RowI} {Q AQ X Y : QInterval}
    {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (MR : rowIntervals r=some B) (HQ : Holds Q q) (AQ0 : fastA0Box Q=some AQ)
    (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (D : A0 x≠A0 y) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : cell r B Q AQ X Y margin (mkAxis r B X) (mkAxis r B Y)=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  have AQok := fastA0Box_sound HQ AQ0
  rcases Bool.or_eq_true_iff.mp H with H|H
  · rcases Bool.or_eq_true_iff.mp H with H|H
    · exact fastCell_sound M A MR HQ AQok HX HY X0 Y0 W D Fit H
    · exact rawCell_sound M A MR HQ AQ0 HX HY X0 Y0 W Fit H
  · unfold xFaceCell at H
    cases e : xFaceLower r B AQ X Y
        (FranklV22YZLateFastAxisCachedCenterRows.mkAxisBoth r B X)
        (FranklV22YZLateFastAxisCachedCenterRows.mkAxisBoth r B Y) with
    | none=>simp [mkAxis,e] at H
    | some l =>
      have Hm : margin<l := of_decide_eq_true (by simpa only [mkAxis,e] using H)
      have h := (Rat.cast_lt.mpr Hm).trans_le (xFaceLower_sound M MR AQok HX HY e)
      unfold genuinePaidPair
      rw [actual_two_rate_value_eq D Fit]
      exact h

theorem cover_sound (n : ℕ) {r : Row} {B : RowI} {Q AQ : QInterval}
    {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (MR : rowIntervals r=some B) (HQ : Holds Q q) (AQ0 : fastA0Box Q=some AQ)
    {X Y : QInterval} (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (D : A0 x≠A0 y) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : cover r B Q AQ margin n X Y (mkAxis r B X) (mkAxis r B Y)=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  induction n generalizing X Y with
  | zero => exact cell_sound M A MR HQ AQ0 HX HY X0 Y0 W D Fit H
  | succ n ih =>
    rw [cover] at H
    rcases Bool.or_eq_true_iff.mp H with E|E
    · exact cell_sound M A MR HQ AQ0 HX HY X0 Y0 W D Fit E
    · split at E
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp E
        rcases box_cases HX with P|P
        · exact ih P HY T
        · exact ih P HY U
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp E
        rcases box_cases HY with P|P
        · exact ih HX P T
        · exact ih HX P U

theorem band_sound (n : ℕ) {r : Row} {Q X Y : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (D : A0 x≠A0 y) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : band r Q X Y margin n=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  unfold band at H
  split at H
  · next B AQ eb ea => exact cover_sound n M A eb HQ ea HX HY X0 Y0 W D Fit H
  · contradiction

end FranklV22YZLateTightWeightCachedHybrid
#print axioms FranklV22YZLateTightWeightCachedHybrid.band_sound

