import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
namespace FranklHeldOrientationBinomialTiltFour

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

/-- Clear the positive denominator after x=1+v. -/
theorem upper_polynomial (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    4*(1+u)^2*(4+8*u*(1+v)^3+4*u^2*(1+v)^4)^3 ≤
      ((4+2*u)+(6*u+4*u^2)*(1+v)^3)^4 := by
  have E : ((4+2*u)+(6*u+4*u^2)*(1+v)^3)^4 -
      4*(1+u)^2*(4+8*u*(1+v)^3+4*u^2*(1+v)^4)^3 =
    1920*u^2*v^2 +
    4864*u^2*v^3 +
    4992*u^2*v^4 +
    2304*u^2*v^5 +
    384*u^2*v^6 +
    9216*u^3*v^2 +
    44160*u^3*v^3 +
    97152*u^3*v^4 +
    124416*u^3*v^5 +
    98688*u^3*v^6 +
    47616*u^3*v^7 +
    12672*u^3*v^8 +
    1408*u^3*v^9 +
    17664*u^4*v^2 +
    116736*u^4*v^3 +
    358416*u^4*v^4 +
    676416*u^4*v^5 +
    873504*u^4*v^6 +
    809088*u^4*v^7 +
    543408*u^4*v^8 +
    258944*u^4*v^9 +
    82464*u^4*v^10 +
    15552*u^4*v^11 +
    1296*u^4*v^12 +
    16896*u^5*v^2 +
    135296*u^5*v^3 +
    496896*u^5*v^4 +
    1102848*u^5*v^5 +
    1636992*u^5*v^6 +
    1694208*u^5*v^7 +
    1233408*u^5*v^8 +
    620416*u^5*v^9 +
    205056*u^5*v^10 +
    39936*u^5*v^11 +
    3456*u^5*v^12 +
    8064*u^6*v^2 +
    72704*u^6*v^3 +
    296448*u^6*v^4 +
    719616*u^6*v^5 +
    1150848*u^6*v^6 +
    1265664*u^6*v^7 +
    968064*u^6*v^8 +
    507648*u^6*v^9 +
    174336*u^6*v^10 +
    35328*u^6*v^11 +
    3200*u^6*v^12 +
    1536*u^7*v^2 +
    14848*u^7*v^3 +
    64512*u^7*v^4 +
    165888*u^7*v^5 +
    279552*u^7*v^6 +
    322560*u^7*v^7 +
    258048*u^7*v^8 +
    141312*u^7*v^9 +
    50688*u^7*v^10 +
    10752*u^7*v^11 +
    1024*u^7*v^12 := by ring
  apply sub_nonneg.mp
  rw [E]
  positivity

/-- Clear the positive denominator after x=v/(1+v). -/
theorem lower_polynomial (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    4*(1+u)^2*(4*(1+v)^4+8*u*v^3*(1+v)+4*u^2*v^4)^3 ≤
      ((4+2*u)*(1+v)^3+(6*u+4*u^2)*v^3)^4 := by
  have E : ((4+2*u)*(1+v)^3+(6*u+4*u^2)*v^3)^4 -
      4*(1+u)^2*(4*(1+v)^4+8*u*v^3*(1+v)+4*u^2*v^4)^3 =
    128*u^2 +
    1536*u^2*v^1 +
    8448*u^2*v^2 +
    28416*u^2*v^3 +
    64896*u^2*v^4 +
    104448*u^2*v^5 +
    118656*u^2*v^6 +
    92928*u^2*v^7 +
    47616*u^2*v^8 +
    14336*u^2*v^9 +
    1920*u^2*v^10 +
    128*u^3 +
    1536*u^3*v^1 +
    8448*u^3*v^2 +
    29312*u^3*v^3 +
    72192*u^3*v^4 +
    130560*u^3*v^5 +
    173952*u^3*v^6 +
    168960*u^3*v^7 +
    114432*u^3*v^8 +
    48000*u^3*v^9 +
    9216*u^3*v^10 +
    16*u^4 +
    192*u^4*v^1 +
    1056*u^4*v^2 +
    4480*u^4*v^3 +
    15792*u^4*v^4 +
    41088*u^4*v^5 +
    77856*u^4*v^6 +
    108096*u^4*v^7 +
    102672*u^4*v^8 +
    59904*u^4*v^9 +
    17664*u^4*v^10 +
    128*u^5*v^3 +
    1152*u^5*v^4 +
    4608*u^5*v^5 +
    13440*u^5*v^6 +
    29184*u^5*v^7 +
    39552*u^5*v^8 +
    33664*u^5*v^9 +
    16896*u^5*v^10 +
    384*u^6*v^6 +
    2304*u^6*v^7 +
    4992*u^6*v^8 +
    7936*u^6*v^9 +
    8064*u^6*v^10 +
    512*u^7*v^9 +
    1536*u^7*v^10 := by ring
  apply sub_nonneg.mp
  rw [E]
  positivity

theorem binomial_moment_polynomial_four {u x : ℝ} (hu : 0≤u) (xh : 0≤x) :
    4*(1+u)^2*(4+8*u*x^3+4*u^2*x^4)^3 ≤
      ((4+2*u)+(6*u+4*u^2)*x^3)^4 := by
  rcases le_or_gt 1 x with h|h
  · have H := upper_polynomial u (x-1) hu (sub_nonneg.mpr h)
    have E : 1+(x-1)=x := by ring
    rwa [E] at H
  · let v := x/(1-x)
    have hv : 0≤v := div_nonneg xh (sub_pos.mpr h).le
    have D : 0<1+v := by linarith
    have H := lower_polynomial u v hu hv
    have E : x*(1+v)=v := by dsimp [v]; field_simp [ne_of_gt (sub_pos.mpr h)] <;> ring
    have E3 : x^3*(1+v)^3=v^3 := by rw [←mul_pow,E]
    have E4 : x^4*(1+v)^4=v^4 := by rw [←mul_pow,E]
    have A : (4+8*u*x^3+4*u^2*x^4)*(1+v)^4 =
        4*(1+v)^4+8*u*v^3*(1+v)+4*u^2*v^4 := by
      calc
        _ = 4*(1+v)^4+8*u*(x^3*(1+v)^3)*(1+v)+4*u^2*(x^4*(1+v)^4) := by ring
        _ = _ := by rw [E3,E4]
    have B : ((4+2*u)+(6*u+4*u^2)*x^3)*(1+v)^3 =
        (4+2*u)*(1+v)^3+(6*u+4*u^2)*v^3 := by
      rw [add_mul,mul_assoc,E3]
    rw [←A,←B,mul_pow,mul_pow,←pow_mul,←pow_mul,show (4:ℕ)*3=3*4 by decide,←mul_assoc] at H
    exact (mul_le_mul_right (pow_pos D _)).mp H

end FranklHeldOrientationBinomialTiltFour
#print axioms FranklHeldOrientationBinomialTiltFour.binomial_moment_polynomial_four

