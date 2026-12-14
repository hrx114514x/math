import Suite.FranklV22YZE2Paid
import Suite.FranklV22YZS16FeaturePayment
import Suite.FranklV22YZSharpAffineGlobal
namespace FranklV22YZE2Whole
open Real Set Finset FranklV22YZActualExteriorDebit FranklV22YZActualSecondPlane
open FranklV22YZS12GateOptimizer FranklV22YZS12GateUpper FranklV22YZExteriorPrices
open FranklV22YZEndpointSharpActual FranklV22YZBreakpoints FranklV22ShiftEntropyConcave
open FranklV22YZS16FeaturePayment FranklV22YZS16GateFloor FranklV22YZE2Paid
open scoped BigOperators
theorem actual_whole_e2_payment_of_source_debit {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (w x : I→ℝ) (tr : I→C) (T : ℝ)
    (hT : 9.55≤T) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hm : 0.61120≤WAvg w x) (he : WAvg w (fun i=>h (x i))∈Icc (0.09:ℝ) 0.295)
    (hDebit : 0.61230≤WAvg w x→debit w x≤0.21576*actualWeightedOptimizer w x tr) :
    (0.0000040593:ℝ)<sourceSite T (WAvg w x) (WAvg w (fun i=>h (x i)))
      (actualWeightedOptimizer w x tr) (debit w x)
      (∑ i,∑ j,w i*w j*Jsharp2 (x i) (x j)) +
      0.97*secondStock (WAvg w x) (WAvg w (fun i=>qRate (x i))) (markEll w x) (markLeak w x) := by
  by_cases H : WAvg w x≤0.61230
  · exact actual_low_ordinary_e2_all_T w x tr T hT hw hW hx ⟨hm,H⟩ he
  · have M : 0.61230≤WAvg w x := le_of_not_ge H
    have P := actual_high_source_payment_from_checked w x tr T 0.61230 0.21576 0.003974 hT hw hW hx
      (by norm_num) M (by norm_num [gamma]) FranklV22YZSharpAffineNewDual.original_affine_global
      (hDebit M) (by norm_num [sigma,a,gamma,GE,BE])
    have G := actual_gate_floor_from_entropy w x tr hw hW hx he.1
    have K : (0.0000040593:ℝ)<0.003974*actualWeightedOptimizer w x tr := by
      have B := mul_le_mul_of_nonneg_left G (by norm_num : 0≤(0.003974:ℝ))
      linarith only [B]
    exact (K.trans_le P).trans_le (le_add_of_nonneg_right (by
      unfold secondStock
      exact mul_nonneg (by norm_num) (div_nonneg (le_max_left _ _) (by norm_num))))
#print axioms actual_whole_e2_payment_of_source_debit
end FranklV22YZE2Whole
