import Suite.FranklV22YZLateTightWeightCachedHybrid
import Suite.FranklV22YZLateFastCertifiedYFace

namespace FranklV22YZLateTightWeightTwoFaces
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateFastActualCompactCenterRows (score)
open FranklV22YZLateActualBivariateRateCenter (actual_two_rate_value_eq)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZLateTightWeightCachedHybrid (Axis mkAxis)
open FranklV22YZLateFastCertifiedYFace (yFaceLower yFaceLower_sound)

def cell (r : Row) (B : RowI) (Q AQ X Y : QInterval) (margin : ℚ) (ax ay : Axis) : Bool :=
  FranklV22YZLateTightWeightCachedHybrid.cell r B Q AQ X Y margin ax ay ||
    match yFaceLower r B AQ X Y ax.center ay.center with
    | some u=>decide (margin<u)
    | none=>false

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

theorem cell_sound {r : Row} {B : RowI} {Q AQ X Y : QInterval}
    {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (MR : rowIntervals r=some B) (HQ : Holds Q q) (AQ0 : fastA0Box Q=some AQ)
    (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (D : A0 x≠A0 y) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : cell r B Q AQ X Y margin (mkAxis r B X) (mkAxis r B Y)=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  unfold cell at H
  rcases Bool.or_eq_true_iff.mp H with H|H
  · exact FranklV22YZLateTightWeightCachedHybrid.cell_sound M A MR HQ AQ0 HX HY X0 Y0 W D Fit H
  · cases hf : yFaceLower r B AQ X Y
        (FranklV22YZLateFastAxisCachedCenterRows.mkAxisBoth r B X)
        (FranklV22YZLateFastAxisCachedCenterRows.mkAxisBoth r B Y) with
    | none => simp [mkAxis,hf] at H
    | some l =>
      have Hm : margin<l := of_decide_eq_true (by simpa only [mkAxis,hf] using H)
      have U := (Rat.cast_lt.mpr Hm).trans_le (yFaceLower_sound M MR (fastA0Box_sound HQ AQ0) HX HY hf)
      unfold genuinePaidPair
      rw [actual_two_rate_value_eq D Fit]
      exact U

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

end FranklV22YZLateTightWeightTwoFaces
#print axioms FranklV22YZLateTightWeightTwoFaces.band_sound


