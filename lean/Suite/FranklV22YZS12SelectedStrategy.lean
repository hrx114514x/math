import Suite.FranklV22YZS12PastSigns
import Suite.FranklV22YZS12OptimizerAttainment

namespace FranklV22YZS12PastSigns
open Real Set Finset FranklV22YZS12GateOptimizer FranklV22YZActualConditionalGate
open scoped BigOperators
variable {I C S : Type*} [Fintype I] [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

theorem source_choose_before_past_sign_mixture (w x : I→ℝ) (signLabel : I→S)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    ∃ d : Choice, sourceOptimizer w x≤pastSignLocalPayoff d w x signLabel := by
  obtain ⟨d,u,hu,A⟩ := sourceOptimizer_attains w x hx
  exact ⟨d,A.trans_le (paid_calibrated_threshold_after_sign_jensen d w x signLabel u hw hW hx)⟩

theorem weighted_source_choose_before_past_signs (w x : I→ℝ) (topTrace : I→C)
    (signLabel : C→I→S) (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    ∃ d : C→Choice, actualWeightedOptimizer w x topTrace≤
      ∑ k,traceMass w topTrace k * pastSignLocalPayoff (d k) (tracePosterior w topTrace k) x (signLabel k) := by
  classical
  have B (k : C) := source_choose_before_past_sign_mixture (tracePosterior w topTrace k) x (signLabel k)
    (tracePosterior_nonneg w topTrace hw k) (tracePosterior_total w topTrace hW k) hx
  choose d hd using B
  refine ⟨d,sum_le_sum ?_⟩
  intro k _
  exact mul_le_mul_of_nonneg_left (hd k) (traceMass_nonneg w topTrace hw k)
#print axioms weighted_source_choose_before_past_signs
end FranklV22YZS12PastSigns
