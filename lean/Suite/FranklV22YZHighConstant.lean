import Suite.FranklV22ShiftAnalyticTableR
import Suite.FranklV22YZHighTransfer

namespace FranklV22YZHighConstant
open FranklV22ShiftRatEntropy FranklV22ShiftEntropyConcave FranklV22ShiftAnalyticTableR
open FranklV22ShiftJoinNumbers

def s : ℚ := 0.6112
def b : ℚ := 257363/27800
def L : ℚ := 9.55*0.2224
def μ : ℚ := qTheta*s+(1-qTheta)*s^2
def y₂ : ℚ := s^2+2*(1/4)*s*(1-s)
def y₃ : ℚ := s^2+2*(1/8)*s*(1-s)
def low : ℚ := 0.03*Hlo y₂+0.97*Hlo y₃+b*Hlo (s^2)+L*Hlo μ-
      (1+b+L)*Hhi s-qTheta*0.000072-(1-qTheta)*0.00145

theorem numeric_inputs : valid y₂ ∧ valid y₃ ∧ valid (s^2) ∧ valid μ ∧ valid s ∧
    (0.0000364:ℚ)<low := by native_decide

noncomputable def C₀ : ℝ :=
  0.03*h (y₂:ℝ)+0.97*h (y₃:ℝ)+(b:ℝ)*h ((s^2:ℚ):ℝ)+(L:ℝ)*h (μ:ℝ)-
    (1+(b:ℝ)+(L:ℝ))*h (s:ℝ)

/-- Actual YZ v1 Appendix A.2 row 5, derived from the formally bounded
logarithms and exact paper constants. -/
theorem high_positive_margin : (0.0000364:ℝ)<C₀-theta*0.000072-(1-theta)*0.00145 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,hb⟩ := numeric_inputs
  have e₁ := (bounded_h y₂ h₁).1
  have e₂ := (bounded_h y₃ h₂).1
  have e₃ := (bounded_h (s^2) h₃).1
  rw [Rat.cast_pow] at e₃
  have e₄ := (bounded_h μ h₄).1
  have e₅ := (bounded_h s h₅).2
  have hb' : ((0.0000364:ℚ):ℝ)<(low:ℝ) := Rat.cast_lt.mpr hb
  have hb'' : (0.0000364:ℝ)<(low:ℝ) := by simpa only [Rat.cast_ofScientific] using hb'
  apply hb''.trans_le
  unfold low C₀
  push_cast
  rw [theta_cast]
  have hB : (0:ℝ)≤(b:ℝ) := by norm_num [b]
  have hL : (0:ℝ)≤(L:ℝ) := by norm_num [L]
  apply sub_le_sub_right
  apply sub_le_sub_right
  exact sub_le_sub (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left e₁ (by norm_num)) (mul_le_mul_of_nonneg_left e₂ (by norm_num)))
    (mul_le_mul_of_nonneg_left e₃ hB)) (mul_le_mul_of_nonneg_left e₄ hL))
    (mul_le_mul_of_nonneg_left e₅ (by positivity))

end FranklV22YZHighConstant
#print axioms FranklV22YZHighConstant.high_positive_margin
