import Suite.FranklV22YZS12GateOptimizer
import Suite.FranklV22YZActualConditionalGate

namespace FranklV22YZS12GateOptimizer
open Real Set Finset FranklV22YZActualConditionalGate FranklV22YZActualSecondPlane
open scoped BigOperators
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
noncomputable def actualWeightedOptimizer (w x : I→ℝ) (topTrace : I→C) : ℝ :=
  ∑ k,traceMass w topTrace k*sourceOptimizer (tracePosterior w topTrace k) x

theorem original_weighted_gate (w x : I→ℝ) (topTrace : I→C)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    ∀ u : ℝ,(gAbove w x u)^2+(gBelow w x u)^2/(1-aAbove w x u)≤actualWeightedOptimizer w x topTrace := by
  intro u
  apply common_gate_dominates_actual_threshold w x (tracePosterior w topTrace) (traceMass w topTrace)
    (actualWeightedOptimizer w x topTrace) u (traceMass_nonneg w topTrace hw)
    (traceMass_total w topTrace hW) (tracePosterior_nonneg w topTrace hw)
    (tracePosterior_total w topTrace hW) hx (tracePosterior_reassembles w topTrace hw)
  apply sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left
    (optimizer_independent_all_thresholds (tracePosterior w topTrace k) x u
      (tracePosterior_nonneg w topTrace hw k) (tracePosterior_total w topTrace hW k) hx)
    (traceMass_nonneg w topTrace hw k)
#print axioms original_weighted_gate
end FranklV22YZS12GateOptimizer
