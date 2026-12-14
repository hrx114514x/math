import Suite.PrattResumeLongLinkWeight

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Weighted middle-band contribution after applying the verified AP bound.
    The constant 4 rather than 3 keeps the entire closed middle range. -/
theorem pratt_large_link_middle_rate (u v L U H : ℝ) (σ : ℕ)
    (hu : 0<u) (hv : 0<v) (hL : 0<L) (hH : 0≤H)
    (hU : 0<U) (hVU : U≤v) (huL : u≤2*L) (hvL : v≤2*L) :
    ((1+H/v)/L+1/(v*(1+Real.log (v/U))^2))*(u/(u+v))^σ ≤
      4*(u^σ/(u+v)^(σ+1)) + H/(v*L) + 1/(v*(1+Real.log (v/U))^2) := by
  let w := 1+Real.log (v/U)
  let g := (u/(u+v))^σ
  have hSum : 0<u+v := by positivity
  have hw : 0<w := by
    unfold w
    linarith [Real.log_nonneg ((le_div_iff₀ hU).mpr (by simpa using hVU))]
  have hg0 : 0≤g := by dsimp [g]; positivity
  have hg1 : g≤1 := by
    exact pow_le_one₀ (div_nonneg hu.le hSum.le)
      (by apply (div_le_iff₀ hSum).mpr; linarith)
  have hLinv : 1/L≤4/(u+v) := by
    apply (div_le_div_iff₀ hL hSum).mpr
    nlinarith
  have hGain : (1/L)*g≤4*(u^σ/(u+v)^(σ+1)) := by
    refine (mul_le_mul_of_nonneg_right hLinv hg0).trans_eq ?_
    unfold g
    rw [div_pow,pow_succ]
    field_simp [hSum.ne'] <;> ring
  have hη : (H/(v*L))*g≤H/(v*L) :=
    mul_le_of_le_one_right (by positivity) hg1
  have htail : (1/(v*w^2))*g≤1/(v*w^2) :=
    mul_le_of_le_one_right (by positivity) hg1
  change ((1+H/v)/L+1/(v*w^2))*g≤_
  rw [add_mul,add_div,add_mul,div_div]
  linarith

/-- The pointwise high-band prime estimate O(M/v) (Brun–Titchmarsh in the
    manuscript) gives exactly the same summable weighted tail. -/
theorem pratt_large_link_high_rate (u v : ℝ) (σ : ℕ)
    (hu : 0<u) (hv : 0<v) (huv : u≤v) :
    (1/v)*(u/(u+v))^σ ≤ 2*(u^σ/(u+v)^(σ+1)) := by
  have hSum : 0<u+v := by positivity
  have hLinv : 1/v≤2/(u+v) := by
    apply (div_le_div_iff₀ hv hSum).mpr
    nlinarith
  refine (mul_le_mul_of_nonneg_right hLinv
    (pow_nonneg (div_nonneg hu.le hSum.le) _)).trans_eq ?_
  rw [div_pow,pow_succ]
  field_simp [hSum.ne'] <;> ring

#print axioms pratt_large_link_middle_rate
#print axioms pratt_large_link_high_rate
end
end Pratt
