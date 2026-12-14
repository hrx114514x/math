import Suite.FranklV22ThreeCopyCapLimit
import Suite.FranklV22ThreeCopyFlagAverage

namespace FranklV22ThreeCopyRepairLimit
open Filter Real
open scoped Topology

/-- The exact average union repair bound for three arms and eight flag
patterns shrinks to zero. Thus the finite-alphabet entropy correction
also tends to zero. -/
theorem union_error_entropy_vanish (e : ℕ→ℝ) (N : ℝ)
    (he : ∀ n,0≤e n)
    (hu : ∀ n, e n≤3*sqrt (3*log 2/(2*((n:ℝ)+1)))) :
    Tendsto (fun n => binEntropy (e n)+e n*log N) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)+1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hz := tendsto_inv_atTop_zero.comp hi
  have hz' : Tendsto (fun n : ℕ => (3*log 2/2)*(((n:ℝ)+1)⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hz.const_mul (3*log 2/2)
  have ht : Tendsto (fun n : ℕ => 3*sqrt (3*log 2/(2*((n:ℝ)+1)))) atTop (𝓝 0) := by
    have hh := (continuous_sqrt.continuousAt.tendsto.comp hz').const_mul (3:ℝ)
    simp only [Function.comp_apply,sqrt_zero,mul_zero] at hh
    convert hh using 1
    ext n
    rw [mul_comm (2:ℝ),←div_div,div_eq_mul_inv]
    congr 2 <;> ring
  exact FranklV22ThreeCopyCapLimit.repair_error_vanish (squeeze_zero he hu ht) N

end FranklV22ThreeCopyRepairLimit
#print axioms FranklV22ThreeCopyRepairLimit.union_error_entropy_vanish
