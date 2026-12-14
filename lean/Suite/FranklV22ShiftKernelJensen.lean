import Suite.FranklV22ShiftKernelGeometric

namespace FranklV22ShiftKernelJensen
open Finset Filter Real
open FranklV22ShiftEntropyClosed FranklV22ShiftEntropySeries FranklV22ShiftEntropyConcave
open scoped Topology

noncomputable def kfun (k z : ℝ) := h z-k*z

noncomputable def cut (k z : ℝ) (N : ℕ) :=
  1-k-log z - ∑ n∈range N,coef n*z^(n-1)

theorem cut_limit (k z : ℝ) (hz : 0<z) (hz1 : z≤1) :
    Tendsto (cut k z) atTop (𝓝 (kfun k z/z)) := by
  have hh := closed_limit k z 1 hz.le hz1 zero_le_one le_rfl (by simpa)
  simp only [mul_one] at hh
  convert hh.div_const z using 1
  ext N
  unfold cut
  have he : (∑ n∈range N,coef n*z^n) = z*(∑ n∈range N,coef n*z^(n-1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    cases n with
    | zero => simp [coef]
    | succ n => simp [pow_succ]; ring
  rw [he]
  simp only [v,log_one,mul_zero,sub_zero,one_mul]
  field_simp [hz.ne']
  ring

/-- Jensen for the genuine transformed entropy kernel follows termwise:
each normalized Taylor monomial obeys the elementary square inequality. -/
theorem kernel_midpoint (k x y : ℝ) (hx : 0<x) (hy : 0<y) (hx1 : x≤1) (hy1 : y≤1) :
    (kfun k (x*x)/(x*x)+kfun k (y*y)/(y*y))/2 ≤ kfun k (x*y)/(x*y) := by
  have hxx := cut_limit k (x*x) (mul_pos hx hx)
    (by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)])
  have hyy := cut_limit k (y*y) (mul_pos hy hy)
    (by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hy1)])
  have hxy := cut_limit k (x*y) (mul_pos hx hy)
    (by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hy1)])
  apply le_of_tendsto_of_tendsto ((hxx.add hyy).div_const 2) hxy
  apply Eventually.of_forall
  intro N
  have hS : 2*(∑ n∈range N,coef n*(x*y)^(n-1)) ≤
      (∑ n∈range N,coef n*(x*x)^(n-1))+(∑ n∈range N,coef n*(y*y)^(n-1)) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro n _
    simp only [mul_pow]
    have hz := mul_nonneg (coef_nonneg n) (sq_nonneg (x^(n-1)-y^(n-1)))
    nlinarith only [hz]
  unfold cut
  rw [log_mul hx.ne' hx.ne',log_mul hy.ne' hy.ne',log_mul hx.ne' hy.ne']
  linarith only [hS]

theorem entropy_geometric (k x y : ℝ) (hx : 0<x) (hy : 0<y) (hx1 : x≤1) (hy1 : y≤1)
    (hu : 0≤kfun k (x*x)) (hv : 0≤kfun k (y*y)) :
    sqrt (kfun k (x*x))*sqrt (kfun k (y*y))≤kfun k (x*y) :=
  FranklV22ShiftKernelGeometric.geometric_lower (kfun k) hx hy hu hv (kernel_midpoint k x y hx hy hx1 hy1)

end FranklV22ShiftKernelJensen
#print axioms FranklV22ShiftKernelJensen.entropy_geometric
