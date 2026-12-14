import Suite.FranklV22ShiftEntropyClosed
namespace FranklV22ShiftKernelGeometric
open Real Set
/-- Geometric-mean minorant from the concavity of the transformed kernel.
Only Jensen for the transform is needed, not concavity of its logarithm. -/
theorem geometric_lower (f : ℝ→ℝ) {x y : ℝ} (hx : 0<x) (hy : 0<y)
    (hf : 0≤f (x*x)) (hg : 0≤f (y*y))
    (hmid : (f (x*x)/(x*x)+f (y*y)/(y*y))/2 ≤ f (x*y)/(x*y)) :
    sqrt (f (x*x))*sqrt (f (y*y))≤f (x*y) := by
  have h₁ : 0≤sqrt (f (x*x))/x := div_nonneg (sqrt_nonneg _) hx.le
  have h₂ : 0≤sqrt (f (y*y))/y := div_nonneg (sqrt_nonneg _) hy.le
  have hsx : (sqrt (f (x*x))/x)^2=f (x*x)/(x*x) := by rw [div_pow,sq_sqrt hf,pow_two]
  have hsy : (sqrt (f (y*y))/y)^2=f (y*y)/(y*y) := by rw [div_pow,sq_sqrt hg,pow_two]
  have hh : (sqrt (f (x*x))/x)*(sqrt (f (y*y))/y) ≤ f (x*y)/(x*y) := by
    nlinarith only [sq_nonneg (sqrt (f (x*x))/x-sqrt (f (y*y))/y),hsx,hsy,hmid]
  rw [div_mul_div_comm] at hh
  exact (div_le_div_iff_of_pos_right (mul_pos hx hy)).mp hh

end FranklV22ShiftKernelGeometric
#print axioms FranklV22ShiftKernelGeometric.geometric_lower
