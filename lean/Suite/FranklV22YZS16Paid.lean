import Suite.FranklV22YZS16FeaturePayment
import Suite.FranklV22YZS16StrongFeatureDebit
import Suite.FranklV22YZSharpAffineGlobal
namespace FranklV22YZS16Paid
open Real Set Finset FranklV22YZActualExteriorDebit FranklV22YZActualSecondPlane
open FranklV22YZS12GateOptimizer FranklV22YZS12GateUpper FranklV22YZExteriorPrices
open FranklV22YZEndpointSharpActual FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
open FranklV22YZS16FeaturePayment FranklV22YZS16StrongFeatureDebit FranklV22YZFeatureTransfer
open scoped BigOperators
theorem original_feature_paid {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (T : ℝ)
    (hT : 9.55≤T) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : 0.61120≤WAvg w x) (he : 0.09≤WAvg w (fun i=>h (x i)))
    (hFeature : 0.158*WAvg w x≤WAvg w (fun i=>chi (x i))) :
    (0.0000228:ℝ)<sourceSite T (WAvg w x) (WAvg w (fun i=>h (x i)))
      (actualWeightedOptimizer w x tr) (debit w x)
      (∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)) :=
  actual_feature_source_payment_from_checked w x tr T hT hw hW hx hm he
    FranklV22YZSharpAffineNewDual.original_affine_global
    (actual_feature_tier_strong_debit w x tr hw hW hx (by linarith only [hm]) hFeature)
theorem original_feature_high_paid {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (T : ℝ)
    (hT : 9.55≤T) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : 0.61230≤WAvg w x)
    (hFeature : 0.158*WAvg w x≤WAvg w (fun i=>chi (x i))) :
    0.02875*actualWeightedOptimizer w x tr≤sourceSite T (WAvg w x) (WAvg w (fun i=>h (x i)))
      (actualWeightedOptimizer w x tr) (debit w x)
      (∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)) :=
  actual_high_source_payment_from_checked w x tr T 0.61230 0.213 0.02875 hT hw hW hx
    (by norm_num) hm (by norm_num [gamma]) FranklV22YZSharpAffineNewDual.original_affine_global
    (actual_feature_tier_strong_debit w x tr hw hW hx ((by norm_num : (0.6112:ℝ)≤0.61230).trans hm) hFeature)
    (by norm_num [sigma,a,gamma,GE,BE])
#print axioms original_feature_paid
#print axioms original_feature_high_paid
end FranklV22YZS16Paid
