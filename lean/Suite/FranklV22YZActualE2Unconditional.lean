import Suite.FranklV22YZSharpAffineGlobal
import Suite.FranklV22YZActualE2OptimizerPayment
namespace FranklV22YZActualSecondPlane
open Real Set Finset FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave FranklV22YZEndpointSharpActual
open FranklV22YZExteriorPrices
open scoped BigOperators

theorem actual_second_tier_unrestricted_support {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (topTrace : I→C)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : WAvg w x∈Icc (0.61120:ℝ) 0.61230)
    (he : WAvg w (fun i=>h (x i))∈Icc (0.09:ℝ) 0.295)
 :
    let m := WAvg w x
    let e := WAvg w (fun i=>h (x i))
    let D := FranklV22YZActualExteriorDebit.debit w x
    let J := ∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)
    (0.0000040593:ℝ)<
      2*(9.55+(sigma:ℝ)+(a:ℝ))*(m-0.61120)*e+9.55*(gamma:ℝ)*FranklV22YZS12GateOptimizer.actualWeightedOptimizer w x topTrace-
      (9.55+(sigma:ℝ))*D+(a:ℝ)*J+0.97*secondStock m (WAvg w (fun i=>qRate (x i))) (markEll w x) (markLeak w x) := by
  exact actual_second_tier_of_affine w x topTrace hw hW hx hm he
    FranklV22YZSharpAffineNewDual.original_affine_global
#print axioms actual_second_tier_unrestricted_support
end FranklV22YZActualSecondPlane
