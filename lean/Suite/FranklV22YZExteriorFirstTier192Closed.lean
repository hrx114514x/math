import Suite.FranklV22YZExteriorFirstTier192Cells

namespace FranklV22YZExteriorFirstTier192
open FranklV22YZE2SimpleDebit (intervalCheck)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem closed192Lo : intervalCheck certLo192 24 0.05 0.999=true := by native_decide
#print axioms closed192Lo
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem closed192Hi : intervalCheck certHi192 24 0.999 0.9999=true := by native_decide
#print axioms closed192Hi
open Set Finset FranklV22YZExteriorGram FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
open FranklV22YZActualExteriorDebit FranklV22YZS12GateOptimizer FranklV22YZActualSecondPlane
open scoped BigOperators
theorem actual_first_tier_debit {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) (hm : 0.6112≤WAvg w x)
    (he : WAvg w (fun i=>h (x i))≤0.09) :
    debit w x≤0.192*actualWeightedOptimizer w x tr :=
  actual_first_tier_debit_of_closed_cells 24 24 closed192Lo closed192Hi w x tr hw hW hx hm he
#print axioms actual_first_tier_debit
end FranklV22YZExteriorFirstTier192
