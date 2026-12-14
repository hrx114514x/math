import Suite.FranklV22YZLateS30CachedAxisPlan
import Suite.FranklV22YZLateS30Outer001PairTail

set_option maxRecDepth 22000
set_option maxHeartbeats 0

namespace FranklV22YZLateS30Outer001Row1Tiles7To23
open FranklV22YZIntervals
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001DirectedAffine (cutoffQ tailCheck)
open FranklV22YZLateS30Outer001PairTail (tailPairCover)
open FranklV22YZLateS30CachedAxisPlan (checkRect)
open FranklV22YZLateOuterRowCoefficients (Row rowIntervals)

def qCell (i : ℕ) : QInterval := tileAt row1 i
def xCell (i : ℕ) : QInterval := ⟨cutoffQ,(qCell i).hi⟩
def yCell (i : ℕ) : QInterval := ⟨(qCell i).lo,1⟩
def buildCell (i : ℕ) : Option Row := build (qCell i) row1.forced row1.factor row1.fee

def checks (i : ℕ) : Bool :=
  match buildCell i with
  | none=>false
  | some r =>
    admissible r &&
      match rowIntervals r with
      | none=>false
      | some B =>
        tailCheck r B 1.2 0.02 &&
          tailPairCover r B (qCell i) 1.2 0.02 0.001 13 (yCell i) &&
          checkRect r (qCell i) (xCell i) (yCell i) 0.001 12

theorem original_row1_tiles7to23_tail_and_compact : (List.range 17).all (fun j=>checks (7+j))=true := by
  native_decide
#print axioms original_row1_tiles7to23_tail_and_compact
end FranklV22YZLateS30Outer001Row1Tiles7To23
