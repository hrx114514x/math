import Suite.FranklV22YZLateS30Row2AdaptiveLowerBase
namespace FranklV22YZLateS30Row2LowerStrips
open FranklV22YZIntervals
open FranklV22YZLateS30Row2HighEdgeCells (qCell buildAt highX rectCheck)
open FranklV22YZLateS30Outer001RowAssembly (reprice)

def stripY (i : ℕ) (j : Fin 4) : QInterval :=
  if j=0 then ⟨(qCell i).lo,0.875⟩ else if j=1 then ⟨0.875,0.9⟩
  else if j=2 then ⟨0.9,0.945⟩ else ⟨0.945,0.99⟩

def stripCheck (i : ℕ) (j : Fin 4) : Bool :=
  match buildAt i with
  | none => false
  | some b => rectCheck (reprice b 0.012) (qCell i) (highX i) (stripY i j) 0 17

end FranklV22YZLateS30Row2LowerStrips
