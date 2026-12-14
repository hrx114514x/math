import Suite.FranklV22YZLateS30CancelledPairCover
import Suite.FranklV22YZLateS30Outer001RepricedRowAssembly

namespace FranklV22YZLateS30Row2HighEdgeCells
open Set Finset FranklV22YZIntervals
open FranklV22YZLateS30Outer001TileParameters (tileAt row2 build admissible)
open FranklV22YZLateS30Outer001RowAssembly (reprice)
open FranklV22YZLateOuterRowCoefficients (Row rowIntervals)
open FranklV22YZLateS30Outer001DirectedAffine (cutoffQ)
open FranklV22YZLateS30CancelledPairCover (cover cover_sound)
open FranklV22YZLateS30CancelledPairCell (cache)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)

def qCell (i : ℕ) := tileAt row2 i
def buildAt (i : ℕ) := build (qCell i) row2.forced row2.factor row2.fee

/-- Restricted-domain wrapper for the original full-Gram checker. -/
def rectCheck (r : Row) (Q X Y : QInterval) (target : ℚ) (n : ℕ) : Bool :=
  admissible r &&
  match rowIntervals r,fastA0Box Q with
  | some B,some AQ => cover r B AQ target n X Y (cache r B X) (cache r B Y)
  | _,_=>false

theorem rectCheck_sound (n : ℕ) {r : Row} {Q X Y : QInterval} {t : ℚ} {q x y w : ℝ}
    (HQ : Holds Q q) (HX : Holds X x) (HY : Holds Y y)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) (C : rectCheck r Q X Y t n=true) :
    (t:ℝ)<genuinePaidPair r x y w := by
  unfold rectCheck at C
  obtain ⟨H,C⟩ := Bool.and_eq_true_iff.mp C
  split at C
  · next B AQ R EAQ => exact cover_sound n R H EAQ HQ HX HY X0 Y0 W FIT C
  · contradiction

def highX (i : ℕ) : QInterval := ⟨cutoffQ,(qCell i).hi⟩
def highY : QInterval := ⟨0.99,1⟩
def highCandidate (i : ℕ) : Bool :=
  match buildAt i with
  | none=>false
  | some r=>rectCheck (reprice r 0.012) (qCell i) (highX i) highY 0.001 19

set_option maxRecDepth 22000 in
theorem exact_two_high_edge_cells : ([14,15]:List ℕ).all highCandidate=true := by native_decide

theorem actual_high_edge_cells {i : ℕ} {r : Row} {q x y w : ℝ}
    (I : i∈([14,15]:List ℕ)) (R : buildAt i=some r)
    (HQ : Holds (qCell i) q) (Q0 : q∈Ioc (0:ℝ) 1)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (XY : x≤y)
    (CX : (cutoffQ:ℝ)≤x) (CY : 0.99≤y)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.001:ℝ)<genuinePaidPair (reprice r 0.012) x y w := by
  have C := (List.all_eq_true.mp exact_two_high_edge_cells) i I
  unfold highCandidate at C
  rw [R] at C
  obtain ⟨Xq,_⟩ := actual_fitted_rate_between X0 Y0 Q0 XY W FIT
  have HX : Holds (highX i) x := ⟨CX,Xq.trans HQ.2⟩
  have HY : Holds highY y := ⟨by simpa only [highY,Rat.cast_ofScientific] using CY,
    by simpa only [highY,Rat.cast_one] using Y0.2⟩
  simpa only [Rat.cast_ofScientific] using rectCheck_sound 19 HQ HX HY X0 Y0 W FIT C

end FranklV22YZLateS30Row2HighEdgeCells
#print axioms FranklV22YZLateS30Row2HighEdgeCells.actual_high_edge_cells
