import Suite.FranklV22YZLateS30Row2HighEdgeCells
namespace FranklV22YZLateS30Row2AdaptiveUpper
open FranklV22YZLateS30Row2HighEdgeCells (buildAt qCell highX highY rectCheck)
open FranklV22YZLateS30Outer001RowAssembly (reprice)
def adaptiveUpper (i : ℕ) : Bool :=
  match buildAt i with
  | none => false
  | some b => rectCheck (reprice b 0.012) (qCell i) (highX i) highY 0 19
end FranklV22YZLateS30Row2AdaptiveUpper
