import Suite.FranklV22YZLateS30Row2HighEdgeCells
import Suite.FranklV22YZLateS30CachedAxisPlan

namespace FranklV22YZLateS30Row2LastTwoCompactInterior
open Set FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateS30Outer001RowAssembly (reprice)
open FranklV22YZLateS30Outer001DirectedAffine (cutoffQ)
open FranklV22YZLateS30Row2HighEdgeCells (qCell buildAt highX actual_high_edge_cells)
open FranklV22YZLateS30CachedAxisPlan (checkRect checkRect_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZEarlyTangent (A0)

def lowerY (i : ℕ) : QInterval := ⟨(qCell i).lo,0.99⟩
def lowerCandidate (i : ℕ) : Bool :=
  match buildAt i with
  | none=>false
  | some r=>checkRect (reprice r 0.012) (qCell i) (highX i) (lowerY i) 0.001 17

set_option maxHeartbeats 0 in
set_option maxRecDepth 22000 in
theorem exact_lower_two_cells : ([14,15]:List ℕ).all lowerCandidate=true := by native_decide

theorem actual_last_two_compact {i : ℕ} {r : Row} {q x y w : ℝ}
    (I : i∈([14,15]:List ℕ)) (R : buildAt i=some r)
    (HQ : Holds (qCell i) q) (Q0 : q∈Ioc (0:ℝ) 1)
    (X0 : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (XY : x≤y)
    (CX : (cutoffQ:ℝ)≤x) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.001:ℝ)<genuinePaidPair (reprice r 0.012) x y w := by
  by_cases CY : (0.99:ℝ)≤y
  · exact actual_high_edge_cells I R HQ Q0 X0 Y0 XY CX CY W FIT
  · have C := (List.all_eq_true.mp exact_lower_two_cells) i I
    unfold lowerCandidate at C
    rw [R] at C
    obtain ⟨Xq,Qy⟩ := actual_fitted_rate_between X0 Y0 Q0 XY W FIT
    have HX : Holds (highX i) x := ⟨CX,Xq.trans HQ.2⟩
    have HY : Holds (lowerY i) y := ⟨HQ.1.trans Qy,
      by simpa only [lowerY,Rat.cast_ofScientific] using (le_of_lt (lt_of_not_ge CY))⟩
    simpa only [Rat.cast_ofScientific] using checkRect_sound 17 HQ HX HY X0 Y0 W FIT C

end FranklV22YZLateS30Row2LastTwoCompactInterior
#print axioms FranklV22YZLateS30Row2LastTwoCompactInterior.actual_last_two_compact
