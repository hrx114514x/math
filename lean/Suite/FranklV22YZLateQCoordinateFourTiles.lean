import Suite.FranklV22YZLateOuterNumeratorBoxes
import Mathlib.Data.Complex.ExponentialBounds

namespace FranklV22YZLateQCoordinateFourTiles
open Real Set
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklV22YZLateOuterNumerator (A0_antitone_actual)

theorem log_three_le_one_one : log (3:ℝ)≤1.1 := by
  have L : (3:ℝ)^10≤(2.7182818283:ℝ)^11 := by norm_num
  have U : (2.7182818283:ℝ)≤exp 1 := exp_one_gt_d9.le
  have H := L.trans (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7182818283) U 11)
  have G := log_le_log (by positivity : 0<(3:ℝ)^10) H
  rw [log_pow,log_pow,log_exp] at G
  norm_num at G
  linarith

theorem four_actual_q_tiles_entropy_coordinate {q : ℝ}
    (Q0 : 0.622≤q) (Q1 : q≤0.641) (start : (1.05:ℝ)≤A0 0.62675) :
    (1.01:ℝ)≤A0 q := by
  by_cases H : q≤0.62675
  · exact (by norm_num : (1.01:ℝ)≤1.05).trans
      (start.trans (A0_antitone_actual ⟨by linarith,by linarith⟩ (by norm_num) H))
  have H' : 0.62675≤q := le_of_not_ge H
  let f : ℝ→ℝ := fun x=>A0 x+2.801*x
  have D {x : ℝ} (X : x∈Set.Icc (0.62675:ℝ) 0.641) :
      HasDerivAt f ((log (1-x)/x^2)+2.801) x := by
    have B : x∈Set.Ioo (0:ℝ) 1 := ⟨by linarith [X.1],by linarith [X.2]⟩
    simpa only [mul_one] using (A0_derivative x B).add ((hasDerivAt_id x).const_mul (2.801:ℝ))
  have M : MonotoneOn f (Set.Icc (0.62675:ℝ) 0.641) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x h
      exact (D h).continuousAt.continuousWithinAt
    · intro x h
      rw [interior_Icc] at h
      exact (D ⟨h.1.le,h.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x h
      rw [interior_Icc] at h
      rw [(D ⟨h.1.le,h.2.le⟩).deriv]
      have X : 0<x := by linarith [h.1]
      have F : (1/3:ℝ)≤1-x := by linarith [h.2]
      have G := log_le_log (by norm_num : (0:ℝ)<1/3) F
      rw [log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (3:ℝ)≠0),log_one,zero_sub] at G
      have J := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.62675) h.1.le 2)
        (by norm_num : (0:ℝ)≤2.801)
      have K : -2.801*x^2≤log (1-x) := by linarith only [G,J,log_three_le_one_one]
      have E := (le_div_iff₀ (pow_pos X 2)).2 K
      linarith only [E]
  have F := M (show (0.62675:ℝ)∈Set.Icc 0.62675 0.641 from by norm_num)
    (show q∈Set.Icc 0.62675 0.641 from ⟨H',Q1⟩) H'
  dsimp [f] at F
  linarith only [F,start,Q1]

end FranklV22YZLateQCoordinateFourTiles
#print axioms FranklV22YZLateQCoordinateFourTiles.four_actual_q_tiles_entropy_coordinate
