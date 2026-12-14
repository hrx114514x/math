import Suite.FranklV22YZSecondPhysicalPayment
import Suite.FranklV22YZS12WeightedSourceGate
import Suite.FranklV22YZStrongActualGuard
import Suite.FranklV22YZAffineTwoExtremeBands
namespace FranklV22YZActualSecondPlane
open Real Set Finset FranklV22YZSecondTierBreakpoints FranklV22YZSecondTierPlaneSigns
open FranklV22YZBreakpoints FranklV22ShiftEntropyConcave FranklV22YZEndpointSharpActual
open FranklV22YZExteriorPrices
open scoped BigOperators

theorem actual_second_tier_of_global_inputs {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (topTrace : I→C)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : WAvg w x∈Icc (0.61120:ℝ) 0.61230)
    (he : WAvg w (fun i=>h (x i))∈Icc (0.09:ℝ) 0.295)

    (hAff : ∀ i j,FranklV22YZExteriorGram.D (x i) (x j)≤
      0.1898*g (x i)*g (x j)+0.1259*Jsharp2 (x i) (x j))
    (hMargin : ∀ p∈officialPackedRows,∀ y∈Icc (0:ℝ) 1,(0.000000452169:ℝ)<realPlane p y) :
    let m := WAvg w x
    let e := WAvg w (fun i=>h (x i))
    let D := FranklV22YZActualExteriorDebit.debit w x
    let J := ∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)
    (0.0000040593:ℝ)<
      2*(9.55+(sigma:ℝ)+(a:ℝ))*(m-0.61120)*e+9.55*(gamma:ℝ)*FranklV22YZS12GateOptimizer.actualWeightedOptimizer w x topTrace-
      (9.55+(sigma:ℝ))*D+(a:ℝ)*J+0.97*secondStock m (WAvg w (fun i=>qRate (x i))) (markEll w x) (markLeak w x) := by
  exact actual_low_exterior_payment_of_calibration w x (FranklV22YZS12GateOptimizer.actualWeightedOptimizer w x topTrace)
    hw hW hx hm he (FranklV22YZS12GateOptimizer.original_weighted_gate w x topTrace hw hW hx) hAff hMargin
#print axioms actual_second_tier_of_global_inputs
theorem actual_second_tier_of_affine {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (topTrace : I→C)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : WAvg w x∈Icc (0.61120:ℝ) 0.61230)
    (he : WAvg w (fun i=>h (x i))∈Icc (0.09:ℝ) 0.295)

    (hAff : ∀ p q : ℝ,p∈Icc (0:ℝ) 1→q∈Icc (0:ℝ) 1→
      FranklV22YZExteriorGram.D p q≤0.1898*g p*g q+0.1259*Jsharp2 p q) :
    let m := WAvg w x
    let e := WAvg w (fun i=>h (x i))
    let D := FranklV22YZActualExteriorDebit.debit w x
    let J := ∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)
    (0.0000040593:ℝ)<
      2*(9.55+(sigma:ℝ)+(a:ℝ))*(m-0.61120)*e+9.55*(gamma:ℝ)*FranklV22YZS12GateOptimizer.actualWeightedOptimizer w x topTrace-
      (9.55+(sigma:ℝ))*D+(a:ℝ)*J+0.97*secondStock m (WAvg w (fun i=>qRate (x i))) (markEll w x) (markLeak w x) := by
  exact actual_second_tier_of_global_inputs w x topTrace hw hW hx hm he
    (fun i j=>hAff (x i) (x j) (hx i) (hx j)) verified_strong_all_original_real
#print axioms actual_second_tier_of_affine

theorem actual_second_tier_literal_optimizer_extremes {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (topTrace : I→C)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : WAvg w x∈Icc (0.61120:ℝ) 0.61230)
    (he : WAvg w (fun i=>h (x i))∈Icc (0.09:ℝ) 0.295)

    (hs : ∀ i, x i≤0.01 ∨ 0.89≤x i) :
    let m := WAvg w x
    let e := WAvg w (fun i=>h (x i))
    let D := FranklV22YZActualExteriorDebit.debit w x
    let J := ∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)
    (0.0000040593:ℝ)<
      2*(9.55+(sigma:ℝ)+(a:ℝ))*(m-0.61120)*e+9.55*(gamma:ℝ)*FranklV22YZS12GateOptimizer.actualWeightedOptimizer w x topTrace-
      (9.55+(sigma:ℝ))*D+(a:ℝ)*J+0.97*secondStock m (WAvg w (fun i=>qRate (x i))) (markEll w x) (markLeak w x) := by
  exact actual_second_tier_of_global_inputs w x topTrace hw hW hx hm he
    (fun i j=>actual_affine_on_two_extreme_bands (x i) (x j) (hx i) (hx j) (hs i) (hs j))
    verified_strong_all_original_real
#print axioms actual_second_tier_literal_optimizer_extremes
end FranklV22YZActualSecondPlane
