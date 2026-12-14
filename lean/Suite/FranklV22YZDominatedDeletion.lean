import Suite.FranklV22ShiftLateScalar
import Suite.FranklV22ShiftRatLog
open scoped BigOperators
namespace FranklV22YZDominatedDeletion
open Real Finset FranklV22ShiftEntropyConcave
theorem dominant_history_entropy {I : Type*} [Fintype I] (w p : I→ℝ) (dom : I→Bool)
    (hw : ∀ i,0≤w i) (hm : ∀ i, dom i=false → p i=0) :
    (∑ i,w i*h (p i)) ≤ (∑ i, if dom i then w i else 0)*log 2 := by
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  by_cases H : dom i
  · simp only [H,if_true]
    rw [FranklV22ShiftLateScalar.h_eq_bin]
    exact mul_le_mul_of_nonneg_left binEntropy_le_log_two (hw i)
  · have hB : dom i=false := Bool.eq_false_iff.mpr H
    simp [hB,hm i hB,h]
theorem actual_dominated_deletion_legal {I : Type*} [Fintype I] (w p : I→ℝ) (dom : I→Bool)
    (hw : ∀ i,0≤w i) (hm : ∀ i, dom i=false → p i=0)
    (hc : (∑ i, if dom i then w i else 0) ≤ 0.3888) :
    (∑ i,w i*h (p i)) < 0.295 := by
  have A := dominant_history_entropy w p dom hw hm
  have B := mul_le_mul_of_nonneg_right hc (Real.log_nonneg (show (1:ℝ)≤2 by norm_num))
  have W := (FranklV22ShiftRatLog.base_log 2 (by norm_num)).2
  have H : FranklV22ShiftRatLog.hiBase 2 < (0.694:ℚ) := by decide +kernel
  have V : ((FranklV22ShiftRatLog.hiBase 2:ℚ):ℝ) < ((0.694:ℚ):ℝ) := Rat.cast_lt.mpr H
  push_cast at W V
  have H2 := mul_lt_mul_of_pos_left (W.trans_lt V) (by norm_num : (0:ℝ)<0.3888)
  linarith only [A,B,H2]
end FranklV22YZDominatedDeletion
#print axioms FranklV22YZDominatedDeletion.actual_dominated_deletion_legal
