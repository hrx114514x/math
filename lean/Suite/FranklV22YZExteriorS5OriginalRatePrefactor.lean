import Suite.FranklV22YZExteriorS5OriginalRateHellinger

namespace FranklV22YZExteriorS5OriginalRateHellinger
open Real Set

/-- Exact source cancellation of the original union-presence factor.
This expression is the original-rate β integrand, not an approximate cap. -/
theorem original_union_weight_geom_identity {x y : ℝ}
    (X : x∈Ioo (0:ℝ) 1) (Y : y∈Ioo (0:ℝ) 1) :
    (1-x*y)*√(x*(1-y)/(1-x*y))*√(y*(1-x)/(1-x*y)) =
       √(x*(1-x)*y*(1-y)) := by
  let k := 1-x*y
  let a := x*(1-y)
  let b := y*(1-x)
  change k*√(a/k)*√(b/k)=√(x*(1-x)*y*(1-y))
  have P : 0<k := sub_pos.mpr ((mul_lt_mul_of_pos_right X.2 Y.1).trans_le (by simpa using Y.2.le))
  have A : 0≤a := mul_nonneg X.1.le (sub_nonneg.mpr Y.2.le)
  have B : 0≤b := mul_nonneg Y.1.le (sub_nonneg.mpr X.2.le)
  have E : x*(1-x)*y*(1-y)=a*b := by dsimp [a,b]; ring
  rw [E]
  have L : (k*√(a/k)*√(b/k))^2=(√(a*b))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (div_nonneg A P.le),Real.sq_sqrt (div_nonneg B P.le),
      Real.sq_sqrt (mul_nonneg A B)]
    field_simp [P.ne'] <;> ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp L with S|S
  · exact S
  · have L0 : 0≤k*√(a/k)*√(b/k) := by positivity
    have R0 : 0≤√(a*b) := sqrt_nonneg _
    linarith only [S,L0,R0]

end FranklV22YZExteriorS5OriginalRateHellinger
#print axioms FranklV22YZExteriorS5OriginalRateHellinger.original_union_weight_geom_identity
