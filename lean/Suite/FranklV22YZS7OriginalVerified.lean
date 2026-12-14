import Suite.FranklV22YZS7Complete
import Suite.FranklV22YZS7LazyFull
import Suite.FranklV22YZE2Whole
namespace FranklV22YZS7OriginalVerified
open Real Set Finset FranklV22YZS12GateOptimizer FranklV22YZActualSecondPlane
open FranklV22ShiftEntropyConcave FranklV22YZActualExteriorDebit
open FranklV22YZS7Complete FranklV22YZS7LazyReplay FranklV22YZE2Whole
open FranklV22YZS12GateUpper FranklV22YZEndpointSharpActual FranklV22YZExteriorPrices
open scoped BigOperators
theorem actual_original_s7_debit {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) (hm : 0.61135≤WAvg w x)
    (he : WAvg w (fun i=>h (x i))≤0.295) :
    debit w x≤0.21576*actualWeightedOptimizer w x tr :=
  actual_original_s7_from_exact_mixed_replay all_actual_mixed_intervals w x tr hw hW hx hm he

theorem actual_e2_whole_original_payment {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (T : ℝ)
    (hT : 9.55≤T) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : 0.61120≤WAvg w x) (he : WAvg w (fun i=>h (x i))∈Icc (0.09:ℝ) 0.295) :
    (0.0000040593:ℝ)<sourceSite T (WAvg w x) (WAvg w (fun i=>h (x i)))
      (actualWeightedOptimizer w x tr) (debit w x)
      (∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)) +
      0.97*secondStock (WAvg w x) (WAvg w (fun i=>qRate (x i))) (markEll w x) (markLeak w x) :=
  actual_whole_e2_payment_of_source_debit w x tr T hT hw hW hx hm he
    (fun H=>actual_original_s7_debit w x tr hw hW hx ((by norm_num : (0.61135:ℝ)≤0.61230).trans H) he.2)
#print axioms actual_original_s7_debit
#print axioms actual_e2_whole_original_payment
end FranklV22YZS7OriginalVerified
