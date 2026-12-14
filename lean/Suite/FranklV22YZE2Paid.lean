import Suite.FranklV22YZS16FeaturePayment
import Suite.FranklV22YZE2SimpleDebit
import Suite.FranklV22YZActualE2Unconditional
namespace FranklV22YZE2Paid
open Real Set Finset FranklV22YZActualExteriorDebit FranklV22YZActualSecondPlane
open FranklV22YZS12GateOptimizer FranklV22YZS12GateUpper FranklV22YZExteriorPrices
open FranklV22YZEndpointSharpActual FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
open FranklV22YZS16FeaturePayment FranklV22YZE2SimpleDebit
open scoped BigOperators
theorem actual_high_ordinary_e2 {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (T : ℝ)
    (hT : 9.55≤T) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : 0.6137≤WAvg w x) (he : WAvg w (fun i=>h (x i))≤0.295) :
    0.000738*actualWeightedOptimizer w x tr≤sourceSite T (WAvg w x) (WAvg w (fun i=>h (x i)))
      (actualWeightedOptimizer w x tr) (debit w x)
      (∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)) :=
  actual_high_source_payment_from_checked w x tr T 0.6137 0.2177 0.000738 hT hw hW hx
    (by norm_num) hm (by norm_num [gamma]) FranklV22YZSharpAffineNewDual.original_affine_global
    (actual_second_tier_relaxed_debit w x tr hw hW hx ((by norm_num : (0.6112:ℝ)≤0.6137).trans hm) he)
    (by norm_num [sigma,a,gamma,GE,BE])

theorem actual_low_ordinary_e2_all_T {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (T : ℝ)
    (hT : 9.55≤T) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : WAvg w x∈Icc (0.61120:ℝ) 0.61230)
    (he : WAvg w (fun i=>h (x i))∈Icc (0.09:ℝ) 0.295) :
    (0.0000040593:ℝ)<sourceSite T (WAvg w x) (WAvg w (fun i=>h (x i)))
      (actualWeightedOptimizer w x tr) (debit w x)
      (∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)) +
      0.97*secondStock (WAvg w x) (WAvg w (fun i=>qRate (x i))) (markEll w x) (markLeak w x) := by
  have B := actual_second_tier_unrestricted_support w x tr hw hW hx hm he
  change (0.0000040593:ℝ)<sourceSite 9.55 (WAvg w x) (WAvg w (fun i=>h (x i))) _ _ _ + _ at B
  have M := sourceSite_monotone_T 9.55 T (WAvg w x) (WAvg w (fun i=>h (x i)))
    (actualWeightedOptimizer w x tr) (debit w x) (∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j))
    0.2177 hT hm.1 ((by norm_num : (0:ℝ)≤0.09).trans he.1)
    (actualOptimizer_nonneg w x tr hw hW hx)
    (actual_second_tier_relaxed_debit w x tr hw hW hx (by linarith only [hm.1]) he.2) (by norm_num [gamma])
  exact B.trans_le (add_le_add_right M _)
#print axioms actual_high_ordinary_e2
#print axioms actual_low_ordinary_e2_all_T
end FranklV22YZE2Paid
