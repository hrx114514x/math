import Suite.FranklV22YZLateS30CachedAxisPlan
import Suite.FranklV22YZLateS30Outer001PairTail

namespace FranklV22YZLateS30Outer001Row1Tiles24To35
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients (rowIntervals)
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001DirectedAffine (cutoffQ tailCheck)
open FranklV22YZLateS30Outer001PairTail (tailPairCover)
open FranklV22YZLateS30CachedAxisPlan (checkRect)

def candidate (i : ℕ) : Bool :=
  let Q := tileAt row1 i
  let X : QInterval := ⟨cutoffQ,Q.hi⟩
  let Y : QInterval := ⟨Q.lo,1⟩
  match build Q row1.forced row1.factor row1.fee with
  | none => false
  | some r =>
    (match rowIntervals r with
     | none => false
     | some B => tailCheck r B 1.2 0.02 && tailPairCover r B Q 1.2 0.02 0 18 Y) &&
    checkRect r Q X Y 0 18

def batchCheck : Bool := (List.range 12).all (fun j=>candidate (24+j))

set_option maxRecDepth 25000 in
theorem batch_native : batchCheck=true := by native_decide

end FranklV22YZLateS30Outer001Row1Tiles24To35
#print axioms FranklV22YZLateS30Outer001Row1Tiles24To35.batch_native
