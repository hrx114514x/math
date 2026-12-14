import Suite.FranklV22ShiftAnalyticKappa
import Suite.FranklV22ShiftMeshTables

namespace FranklV22ShiftAnalyticTableR
open Real FranklV22ShiftAnalyticKappa FranklV22ShiftRatEntropy
open FranklV22ShiftEntropyConcave FranklV22ShiftJoinNumbers FranklV22ShiftMeshTables

def qTheta : ℚ := (1/2-0.6112^2)/(0.6112-0.6112^2)-0.014
def qMu : ℚ := qTheta*0.6112+(1-qTheta)*0.39
def qRlo : ℚ := Hlo qMu-qTheta*Hhi 0.6112-(1-qTheta)*Hhi 0.39+
    ((1-qTheta)*0.39)*kLo

theorem R_checked : valid qMu ∧ valid 0.6112 ∧ valid 0.39 ∧ R≤qRlo := by native_decide

theorem theta_cast : (qTheta:ℝ)=theta := by norm_num [qTheta,theta]
theorem mu_cast : (qMu:ℝ)=mu := by norm_num [qMu,mu,qTheta,theta]

/-- Frozen R entry encloses the actual tangent intercept in (4). -/
theorem actual_R : (R:ℝ)≤h mu-theta*h 0.6112-(1-theta)*h 0.39+
    ((1-theta)*0.39)*kappa := by
  have hm := (bounded_h qMu R_checked.1).1
  have hs := (bounded_h 0.6112 R_checked.2.1).2
  have hY := (bounded_h 0.39 R_checked.2.2.1).2
  have ht : 0≤theta := by norm_num [theta]
  have hr : 0≤1-theta := by norm_num [theta]
  apply (show (R:ℝ)≤(qRlo:ℝ) from Rat.cast_le.mpr R_checked.2.2.2).trans
  unfold qRlo
  push_cast
  rw [theta_cast]
  rw [mu_cast] at hm
  simp only [Rat.cast_ofScientific] at hs hY ⊢
  exact add_le_add (sub_le_sub (sub_le_sub hm (mul_le_mul_of_nonneg_left hs ht))
      (mul_le_mul_of_nonneg_left hY hr))
    (mul_le_mul_of_nonneg_left kappa_enclosure.1 (by positivity))

end FranklV22ShiftAnalyticTableR
#print axioms FranklV22ShiftAnalyticTableR.actual_R
