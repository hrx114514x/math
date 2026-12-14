import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

def prattLabelStandardNormalDensity (x : ℝ) : ℝ :=
  Real.exp (-(x^2/2))/Real.sqrt (2*Real.pi)

theorem pratt_label_standard_normal_characteristic (t : ℝ) :
    (∫ x : ℝ,Complex.exp (((t*x:ℝ):ℂ)*Complex.I)*
        (prattLabelStandardNormalDensity x:ℂ))=Complex.exp ((-(t^2/2):ℝ):ℂ) := by
  let b : ℂ := ((1/2:ℝ):ℂ)
  let N := Real.sqrt (2*Real.pi)
  have hN : 0<N := Real.sqrt_pos.mpr (by positivity)
  have hB : 0<b.re := by norm_num [b]
  have hF := fourierIntegral_gaussian hB (t:ℂ)
  have hA : ((Real.pi:ℂ)/b)^(1/2:ℂ)=(N:ℂ) := by
    rw [show (Real.pi:ℂ)/b=((2*Real.pi:ℝ):ℂ) by unfold b; push_cast; ring,
      show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast; ring,
      ←Complex.ofReal_cpow (by positivity : 0≤2*Real.pi),←Real.sqrt_eq_rpow]
  have hV : -(t:ℂ)^2/(4*b)=((-(t^2/2):ℝ):ℂ) := by unfold b; push_cast; ring
  have hf (x : ℝ) : Complex.exp (((t*x:ℝ):ℂ)*Complex.I)*
      (prattLabelStandardNormalDensity x:ℂ)=
      (Complex.exp (Complex.I*(t:ℂ)*(x:ℂ))*Complex.exp (-b*(x:ℂ)^2))/(N:ℂ) := by
    unfold prattLabelStandardNormalDensity
    push_cast
    rw [←mul_div_assoc]
    congr 2 <;> congr 1 <;> dsimp [b,N] <;> push_cast <;> ring
  simp_rw [hf]
  rw [integral_div,hF,hA,hV]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hN.ne')

#print axioms pratt_label_standard_normal_characteristic
end
end Pratt
