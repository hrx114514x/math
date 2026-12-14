import Suite.FranklV22YZLateFastCertifiedFace
import Suite.FranklV22YZLateFastHybridCompactCover

namespace FranklV22YZLateFastHybridFaceCover
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFastAxisCachedCenterRows
open FranklV22YZLateFastCertifiedFace (xFaceLower xFaceLower_sound)
open FranklV22YZLateFastActualCompactCenterRows (score)
open FranklV22YZLateFastHybridCompactCover (fastCell fastCell_sound genuinePaidPair)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZLateActualBivariateRateCenter (actual_two_rate_value_eq)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyDirectedFull (left right box_cases)

def xFaceCell (r : Row) (B : RowI) (AQ X Y : QInterval)
    (margin : ℚ) (ax ay : AxisBoth) : Bool :=
  match xFaceLower r B AQ X Y ax ay with
  | none=>false
  | some l=>decide (margin<l)

def cell (r : Row) (B : RowI) (Q AQ X Y : QInterval)
    (margin : ℚ) (ax ay : AxisBoth) : Bool :=
  fastCell r B Q AQ X Y margin ax ay || xFaceCell r B AQ X Y margin ax ay

def cover (r : Row) (B : RowI) (Q AQ : QInterval) (margin : ℚ) :
    ℕ→QInterval→QInterval→AxisBoth→AxisBoth→Bool
  | 0,X,Y,ax,ay=>cell r B Q AQ X Y margin ax ay
  | n+1,X,Y,ax,ay=>cell r B Q AQ X Y margin ax ay ||
    if Y.hi-Y.lo≤X.hi-X.lo then
      cover r B Q AQ margin n (left X) Y (mkAxisBoth r B (left X)) ay &&
      cover r B Q AQ margin n (right X) Y (mkAxisBoth r B (right X)) ay
    else cover r B Q AQ margin n X (left Y) ax (mkAxisBoth r B (left Y)) &&
      cover r B Q AQ margin n X (right Y) ax (mkAxisBoth r B (right Y))

def band (r : Row) (Q X Y : QInterval) (m : ℚ) (n : ℕ) : Bool :=
  match rowIntervals r,fastA0Box Q with
  | some B,some AQ=>cover r B Q AQ m n X Y (mkAxisBoth r B X) (mkAxisBoth r B Y)
  | _,_=>false

theorem cell_sound {r : Row} {B : RowI} {Q AQ X Y : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (MR : rowIntervals r=some B) (HQ : Holds Q q) (AQ0 : Holds AQ (A0 q))
    (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (D : A0 x≠A0 y) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : cell r B Q AQ X Y margin (mkAxisBoth r B X) (mkAxisBoth r B Y)=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  rcases Bool.or_eq_true_iff.mp H with E|E
  · exact fastCell_sound M A MR HQ AQ0 HX HY X0 Y0 W D Fit E
  · unfold xFaceCell at E
    cases e : xFaceLower r B AQ X Y (mkAxisBoth r B X) (mkAxisBoth r B Y) with
    | none=>simp [e] at E
    | some l =>
      have Hm : margin<l := of_decide_eq_true (by simpa only [e] using E)
      have h := (Rat.cast_lt.mpr Hm).trans_le (xFaceLower_sound M MR AQ0 HX HY e)
      unfold genuinePaidPair
      rw [actual_two_rate_value_eq D Fit]
      exact h

theorem cover_sound (n : ℕ) {r : Row} {B : RowI} {Q AQ : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (MR : rowIntervals r=some B) (HQ : Holds Q q) (AQ0 : Holds AQ (A0 q))
    {X Y : QInterval} (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (D : A0 x≠A0 y) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : cover r B Q AQ margin n X Y (mkAxisBoth r B X) (mkAxisBoth r B Y)=true) :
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
  · next B AQ eb ea =>
    exact cover_sound n M A eb HQ (fastA0Box_sound HQ ea) HX HY X0 Y0 W D Fit H
  · contradiction

end FranklV22YZLateFastHybridFaceCover
#print axioms FranklV22YZLateFastHybridFaceCover.band_sound
