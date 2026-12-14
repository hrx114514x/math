import Suite.FranklV22YZLateS30CachedAxisPlan
import Suite.FranklV22YZLateS30Outer001OrderedPairTail

set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace FranklV22YZLateS30Outer001Row1Tiles36To47
open FranklV22YZIntervals
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001DirectedAffine (cutoffQ tailCheck)
open FranklV22YZLateS30Outer001OrderedPairTail (tailPairCover)
open FranklV22YZLateS30CachedAxisPlan (checkRect)
open FranklV22YZLateOuterRowCoefficients (Row rowIntervals)

def qCell (i : ℕ) : QInterval := tileAt row1 i
def xLow : QInterval := ⟨cutoffQ,0.28⟩
def xHigh (i : ℕ) : QInterval := ⟨0.28,(qCell i).hi⟩
def yLow (i : ℕ) : QInterval := ⟨(qCell i).lo,0.99⟩
def yHigh : QInterval := ⟨0.99,1⟩
def yFull (i : ℕ) : QInterval := ⟨(qCell i).lo,1⟩
def buildCell (i : ℕ) : Option Row := build (qCell i) row1.forced row1.factor row1.fee

def depths : ℕ → ℕ×ℕ×ℕ×ℕ
  | 36 => (9,12,5,7)
  | 37 => (9,12,6,7)
  | 38 => (10,12,7,7)
  | 39 => (11,12,7,8)
  | 40 => (11,12,7,8)
  | 41 => (11,12,7,9)
  | 42 => (11,13,7,9)
  | 43 => (11,13,9,9)
  | 44 => (12,14,9,10)
  | 45 => (13,14,11,10)
  | 46 => (13,15,11,12)
  | 47 => (16,17,16,15)
  | _ => (0,0,0,0)

def compactChecks (r : Row) (i : ℕ) : Bool :=
  let (d1,d2,d3,d4) := depths i
  checkRect r (qCell i) xLow (yLow i) 0.0001 d1 &&
    checkRect r (qCell i) (xHigh i) (yLow i) 0.0001 d2 &&
    checkRect r (qCell i) xLow yHigh 0.0001 d3 &&
    checkRect r (qCell i) (xHigh i) yHigh 0.0001 d4

def checks (i : ℕ) : Bool :=
  match buildCell i with
  | none=>false
  | some r =>
    admissible r &&
      match rowIntervals r with
      | none=>false
      | some B =>
        tailCheck r B 1.2 0.02 &&
          tailPairCover r B (qCell i) 1.2 0.02 0.0001 13 (yFull i) &&
          compactChecks r i

theorem original_row1_tiles36to47_tail_and_compact : (List.range 12).all (fun j=>checks (36+j))=true := by
  native_decide
#print axioms original_row1_tiles36to47_tail_and_compact
end FranklV22YZLateS30Outer001Row1Tiles36To47
