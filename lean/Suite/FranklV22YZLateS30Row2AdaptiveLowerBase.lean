import Suite.FranklV22YZLateS30Row2HighEdgeCells
import Suite.FranklV22YZLateS30Row2LastTwoCompactInterior
namespace FranklV22YZLateS30Row2AdaptiveLower
open FranklV22YZLateS30Row2HighEdgeCells (buildAt qCell highX rectCheck)
open FranklV22YZLateS30Row2LastTwoCompactInterior (lowerY)
open FranklV22YZLateS30Outer001RowAssembly (reprice)
def adaptiveLower (i : ℕ) : Bool :=
  match buildAt i with
  | none => false
  | some b => rectCheck (reprice b 0.012) (qCell i) (highX i) (lowerY i) 0 17
end FranklV22YZLateS30Row2AdaptiveLower
