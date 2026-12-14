import Suite.FranklV22YZLateFastRawCached
import Suite.FranklV22YZLateS30Outer001DirectedAffine
import Suite.FranklV22YZLateActualFittedEndpointDispatch
import Suite.FranklV22YZLateFastHybridCompactCover

namespace FranklV22YZLateS30Outer001CompactPair
open Real Set FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box)
open FranklV22YZLateFastRawCached (Axis mkAxis rawPair rawPair_eq)
open FranklV22YZLateFastRawPaidPair (paid_actual_from_checked_cell)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZLateS30Outer001DirectedAffine (cutoffQ)
open FranklV22YZLateS30Outer001TileParameters (admissible admissible_sound)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)

def pass (B : RowI) (AQ : Option QInterval) (target : ℚ) (X Y : QInterval) (ax ay : Axis) : Bool :=
  match rawPair B AQ X Y ax ay with
  | some z=>decide (target<z)
  | none=>false

def cover (r : Row) (B : RowI) (AQ : Option QInterval) (target : ℚ) :
    ℕ → QInterval → QInterval → Axis → Axis → Bool
  | 0,X,Y,ax,ay=>pass B AQ target X Y ax ay
  | n+1,X,Y,ax,ay=>pass B AQ target X Y ax ay ||
    (if Y.hi-Y.lo ≤ X.hi-X.lo then
        cover r B AQ target n (left X) Y (mkAxis r B (left X)) ay &&
        cover r B AQ target n (right X) Y (mkAxis r B (right X)) ay
     else
        cover r B AQ target n X (left Y) ax (mkAxis r B (left Y)) &&
        cover r B AQ target n X (right Y) ax (mkAxis r B (right Y)))

theorem cover_sound (n : ℕ) {r : Row} {B : RowI} {Q : QInterval} {t : ℚ} {q x y w : ℝ}
    (R : rowIntervals r=some B) (H : admissible r=true) (HQ : Holds Q q)
    {X Y : QInterval} (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q)
    (C : cover r B (fastA0Box Q) t n X Y (mkAxis r B X) (mkAxis r B Y)=true) :
    (t:ℝ)<genuinePaidPair r x y w := by
  obtain ⟨M,_,_,_,_,A,_,_,_,_⟩ := admissible_sound H
  have leaf : ∀ {X Y : QInterval}, Holds X x → Holds Y y →
      pass B (fastA0Box Q) t X Y (mkAxis r B X) (mkAxis r B Y)=true →
      (t:ℝ)<genuinePaidPair r x y w := by
    intro X Y HX HY F
    apply paid_actual_from_checked_cell M A HQ HX HY X0 Y0 W FIT
    unfold pass at F
    rw [rawPair_eq] at F
    unfold FranklV22YZLateFastRawPaidPair.rowCellPositive FranklV22YZLateFastRawPaidPair.pairRow
    rw [R]
    cases E : FranklV22YZLateFastRawPaidPair.pairRowAt r B Q X Y <;> simpa [E,Bind.bind,Option.bind] using F
  induction n generalizing X Y with
  | zero => exact leaf HX HY C
  | succ n ih =>
    rw [cover] at C
    rcases Bool.or_eq_true_iff.mp C with F|F
    · exact leaf HX HY F
    · split at F
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp F
        rcases box_cases HX with P|P
        · exact ih P HY T
        · exact ih P HY U
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp F
        rcases box_cases HY with P|P
        · exact ih HX P T
        · exact ih HX P U

def check (r : Row) (Q : QInterval) (target : ℚ) (depth : ℕ) : Bool :=
  admissible r &&
    match rowIntervals r with
    | some B =>
      let X : QInterval := ⟨cutoffQ,Q.hi⟩
      let Y : QInterval := ⟨Q.lo,1⟩
      cover r B (fastA0Box Q) target depth X Y (mkAxis r B X) (mkAxis r B Y)
    | none=>false

theorem check_sound (n : ℕ) {r : Row} {Q : QInterval} {t : ℚ} {q x y w : ℝ}
    (HQ : Holds Q q) (Q0 : q∈Ioc (0:ℝ) 1) (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1)
    (XY : x≤y) (CX : (cutoffQ:ℝ)≤x) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) (C : check r Q t n=true) :
    (t:ℝ)<genuinePaidPair r x y w := by
  obtain ⟨Xq,qY⟩ := actual_fitted_rate_between X0 Y0 Q0 XY W FIT
  have HX : Holds ⟨cutoffQ,Q.hi⟩ x := ⟨CX,Xq.trans HQ.2⟩
  have HY : Holds ⟨Q.lo,1⟩ y := ⟨HQ.1.trans qY,by simpa only [Rat.cast_one] using Y0.2⟩
  unfold check at C
  obtain ⟨H,C⟩ := Bool.and_eq_true_iff.mp C
  split at C
  · next B R => exact cover_sound n R H HQ HX HY X0 Y0 W FIT C
  · contradiction

end FranklV22YZLateS30Outer001CompactPair
#print axioms FranklV22YZLateS30Outer001CompactPair.check_sound
