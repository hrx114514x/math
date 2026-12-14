import Suite.MatroidV10SparsePressureOutside
open scoped BigOperators
namespace MatroidBounds
/-- The exact coefficients in the manuscript's pressure equation (10),
from its internal ordered incidence reversal and its external incidence budget. -/
theorem sparse_pressure_equation_ten
    (k b R D inK inner outer : ℝ)
    (hk : (10^10 : ℝ) ≤ k) (hb : 0 ≤ b) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hCount : b - R/(k/1000) ≤ inK)
    (hCharge : (3*(k/1000))*inK ≤ inner + outer)
    (hInner : inner ≤ 2*R + 500*D)
    (hOuter : outer ≤ b + 1005*R + 1000*D) :
    b ≤ 10^6*(R+D)/k := by
  have hk0 : 0 < k := by linarith
  have hpos : 0 < k/1000 := by positivity
  have hDvd := (div_mul_cancel₀ R hpos.ne')
  have hFirst := mul_le_mul_of_nonneg_left hCount (show 0 ≤ 3*(k/1000) by positivity)
  have hCancel : (3*(k/1000))*(b - R/(k/1000)) = 3*(k/1000)*b-3*R := by
    field_simp
    ring
  rw [hCancel] at hFirst
  have hKB : 1000*b ≤ k*b :=
    mul_le_mul_of_nonneg_right (by linarith) hb
  apply (le_div_iff₀ hk0).mpr
  nlinarith only [hFirst,hCharge,hInner,hOuter,hKB,hR,hD]

#print axioms sparse_pressure_equation_ten
end MatroidBounds
