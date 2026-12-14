import Suite.FranklV22YZLateTightWeightRawCached
import Suite.FranklV22YZLateFastHybridCompactCover

namespace FranklV22YZLateTightRawAxisOnly
open Set Real FranklV22YZIntervals FranklV22YZLateOuterRowCoefficients
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZLateTightWeightRawCached
open FranklV22YZLateFastDirectedCoordinate (fastA0Box)
open FranklV22YZLateTightWeightRawPaidPair (rowCellPositive pairRow pairRowAt paid_actual_from_checked_cell)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyTangent (A0)

def cell (B : RowI) (AQ : Option QInterval) (X Y : QInterval) (margin : ℚ) (ax ay : Axis) : Bool :=
  match rawPair B AQ X Y ax ay with
  | some l=>decide (margin<l)
  | none=>false

def cover (r : Row) (B : RowI) (AQ : Option QInterval) (m : ℚ) :
    ℕ→QInterval→QInterval→Axis→Axis→Bool
  | 0,X,Y,ax,ay=>cell B AQ X Y m ax ay
  | n+1,X,Y,ax,ay=>cell B AQ X Y m ax ay ||
    if Y.hi-Y.lo≤X.hi-X.lo then
      cover r B AQ m n (left X) Y (mkAxis r B (left X)) ay &&
      cover r B AQ m n (right X) Y (mkAxis r B (right X)) ay
    else cover r B AQ m n X (left Y) ax (mkAxis r B (left Y)) &&
      cover r B AQ m n X (right Y) ax (mkAxis r B (right Y))

def band (r : Row) (Q X Y : QInterval) (m : ℚ) (n : ℕ) : Bool :=
  match rowIntervals r with
  | some B => cover r B (fastA0Box Q) m n X Y (mkAxis r B X) (mkAxis r B Y)
  | none => false

theorem cell_sound {r : Row} {B : RowI} {Q X Y : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (I : rowIntervals r=some B) (HQ : Holds Q q)
    (HX : Holds X x) (HY : Holds Y y) (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : cell B (fastA0Box Q) X Y margin (mkAxis r B X) (mkAxis r B Y)=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  unfold cell at H
  rw [rawPair_eq] at H
  apply paid_actual_from_checked_cell M A HQ HX HY X0 Y0 W Fit
  unfold rowCellPositive pairRow
  rw [I]
  cases E : pairRowAt r B Q X Y <;> simpa [E,Bind.bind,Option.bind] using H

theorem cover_sound (n : ℕ) {r : Row} {B : RowI} {Q X Y : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (I : rowIntervals r=some B) (HQ : Holds Q q)
    (HX : Holds X x) (HY : Holds Y y) (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : cover r B (fastA0Box Q) margin n X Y (mkAxis r B X) (mkAxis r B Y)=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  induction n generalizing X Y with
  | zero =>exact cell_sound M A I HQ HX HY X0 Y0 W Fit H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with L|R
    · exact cell_sound M A I HQ HX HY X0 Y0 W Fit L
    · split at R
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
        rcases box_cases HX with P|P
        · exact ih P HY T
        · exact ih P HY U
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
        rcases box_cases HY with P|P
        · exact ih HX P T
        · exact ih HX P U

theorem band_sound (n : ℕ) {r : Row} {Q X Y : QInterval} {margin : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : band r Q X Y margin n=true) :
    (margin:ℝ)<genuinePaidPair r x y w := by
  unfold band at H
  split at H
  · next B E => exact cover_sound n M A E HQ HX HY X0 Y0 W Fit H
  · contradiction

end FranklV22YZLateTightRawAxisOnly
#print axioms FranklV22YZLateTightRawAxisOnly.band_sound
