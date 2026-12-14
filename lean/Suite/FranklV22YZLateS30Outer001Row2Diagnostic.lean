import Suite.FranklV22YZLateS30Row2LastTwoCompactInterior
import Suite.FranklV22YZLateS30Row2LastTwoRepricedTail

namespace FranklV22YZLateS30Outer001Row2Diagnostic
open Set FranklV22YZIntervals
open FranklV22YZLateS30Outer001TileParameters (admissible)
open FranklV22YZLateS30Outer001RowAssembly (reprice)
open FranklV22YZLateS30Outer001DirectedAffine (cutoffQ cutoff tailCheck)
open FranklV22YZLateS30Outer001PairTail (tailPairCover)
open FranklV22YZLateOuterRowCoefficients (Row rowIntervals)
open FranklV22YZLateS30CachedAxisPlan (checkRect)
open FranklV22YZLateS30Row2HighEdgeCells (qCell buildAt highX highY)
open FranklV22YZLateS30Row2LastTwoCompactInterior (lowerY)

def yAll (i : ℕ) : QInterval := ⟨(qCell i).lo,1⟩

def tailPass (r : Row) (i : ℕ) : Bool :=
  admissible r &&
  match rowIntervals r with
  | none => false
  | some B => tailCheck r B 1.2 0 && tailPairCover r B (qCell i) 1.2 0 0 13 (yAll i)

def tilePass (i : ℕ) : Bool :=
  match buildAt i with
  | none=>false
  | some b=>
    let r := reprice b 0.012
    tailPass r i &&
    checkRect r (qCell i) (highX i) (lowerY i) 0 17 &&
    checkRect r (qCell i) (highX i) highY 0 19


def tailOnly (i : ℕ) : Bool :=
  match buildAt i with
  | none => false
  | some r => tailPass (reprice r 0.012) i

def lowerOnly (i : ℕ) : Bool :=
  match buildAt i with
  | none => false
  | some r => checkRect (reprice r 0.012) (qCell i) (highX i) (lowerY i) 0 17

def upperOnly (i : ℕ) : Bool :=
  match buildAt i with
  | none => false
  | some r => checkRect (reprice r 0.012) (qCell i) (highX i) highY 0 19

end FranklV22YZLateS30Outer001Row2Diagnostic
