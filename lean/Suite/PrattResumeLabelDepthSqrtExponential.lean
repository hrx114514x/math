import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
namespace Pratt
noncomputable section

theorem pratt_label_sqrt_quad_sum (a b x y : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hx : 0≤x) (hy : 0≤y) :
    Real.sqrt (a*x^2+b*y^2)≤Real.sqrt a*x+Real.sqrt b*y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,mul_pow,Real.sq_sqrt ha,mul_pow (Real.sqrt b),Real.sq_sqrt hb]
  nlinarith only [show 0≤2*(Real.sqrt a*x)*(Real.sqrt b*y) by positivity]

theorem pratt_label_depth_exp_neg_rpow (T s : ℝ) :
    (Real.exp T)^(-s)=Real.exp (-s*T) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 1
  ring

theorem pratt_label_depth_exp_square (T s : ℝ) :
    (Real.exp (-(s/2)*T))^2=Real.exp (-s*T) := by
  rw [pow_two,←Real.exp_add]
  congr 1
  ring

theorem pratt_label_depth_normalization_exp_bound (T : ℝ) (hT : 0≤T)
    (B : ℝ) (hB : 0≤B) : B*(2*T+6)/Real.exp T≤10*B*Real.exp (-(1/2:ℝ)*T) := by
  have h₁ : 1≤Real.exp (T/2) := Real.one_le_exp (by positivity)
  have h₂ : T/2+1≤Real.exp (T/2) := by simpa [add_comm] using Real.add_one_le_exp (T/2)
  have h₃ : 2*T+6≤10*Real.exp (T/2) := by linarith
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hB) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_div_assoc,mul_div_assoc,←Real.exp_sub,show T/2-T= -(1/2:ℝ)*T by ring]
  ring

#print axioms pratt_label_sqrt_quad_sum
#print axioms pratt_label_depth_exp_neg_rpow
#print axioms pratt_label_depth_exp_square
#print axioms pratt_label_depth_normalization_exp_bound
end
end Pratt
