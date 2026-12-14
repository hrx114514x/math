import Suite.PrattV14MomentParameters

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000

/-- Exact absolute-constant absorption of the O(k U w²) pattern cost.
    B₀ can be chosen once, independently of H,Q,M. -/
theorem pratt_moment_absorb_log_cost (v u A : ℝ) (hu : 0<u) (hA : 0<A)
    (hX : (512*A)^2≤v/u) (hY : 1≤v/u) :
    A*u*(1+Real.log (v/u))^2≤v/32 := by
  let x := v/u
  have hx : 0<x := by dsimp [x]; linarith
  have hx1 : 1≤x := hY
  have hSq : 512*A≤Real.sqrt x :=
    (Real.le_sqrt (by linarith) hx.le).mpr hX
  have hr : 16/Real.sqrt x≤1/(32*A) := by
    have h := div_le_div_of_nonneg_left (show (0:ℝ)≤16 by norm_num)
      (show 0<512*A by positivity) hSq
    have he : (16:ℝ)/(512*A)=1/(32*A) := by field_simp [hA.ne'] <;> ring
    exact h.trans_eq he
  have H := (pratt_log_square_ratio_le x hx1).trans hr
  have H' := (div_le_iff₀ hx).mp H
  have H'' := mul_le_mul_of_nonneg_right H' (show 0≤A*u by positivity)
  have HE : 1/(32*A)*x*(A*u)=v/32 := by
    unfold x
    field_simp [hA.ne',hu.ne'] <;> ring
  rw [HE, mul_comm] at H''
  change A*u*(1+Real.log x)^2≤_
  exact H''

/-- Normalized endpoint error is absorbed by exp(3ℓ/4) and the main
    term by Q exp(-H) once the two explicit exponent inequalities hold. -/
theorem pratt_exception_two_exp_terms (Q ℓ H v : ℝ) (k : ℕ)
    (hQ : Q=Real.exp ℓ) (hH : H≤ℓ/4) (hk : 32*H≤(k:ℝ)*v)
    (loss endpoint : ℝ) (hL : loss≤(k:ℝ)*v/32) (hE : endpoint≤ℓ/4) :
    Q*Real.exp (-(k:ℝ)*v/16+loss)+Real.exp (ℓ/2+endpoint) ≤
      2*Q*Real.exp (-H) := by
  have hq : 0<Q := by rw [hQ]; positivity
  have h1 : Real.exp (-(k:ℝ)*v/16+loss)≤Real.exp (-H) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (ℓ/2+endpoint)≤Q*Real.exp (-H) := by
    rw [hQ,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left h1 hq.le,h2]

/-- Source k bound and v≥12000 U imply the explicit endpoint
    normalization budget using the mild large-scale condition U≤ℓ/48. -/
theorem pratt_endpoint_budget (ℓ U v H : ℝ) (hU : 0<U) (hUV : 12000*U≤v)
    (hUL : U≤ℓ/48) (hH : 0<H) (hHmax : H≤ℓ/4) :
    6*(⌈1000*H/v⌉₊:ℝ)*U≤ℓ/4 := by
  have hv : 0<v := by linarith
  obtain ⟨_,hK,_⟩ := pratt_moment_k_bound ℓ v H hv hH hHmax
  let k : ℝ := (⌈1000*H/v⌉₊:ℕ)
  change 6*k*U≤_
  have hk : 0≤k := by dsimp [k]; positivity
  have he : k*U≤U+ℓ/48 := by
    have H1 : (k-1)*v≤250*ℓ := by dsimp [k]; linarith
    by_cases h : 1≤k
    · have H2 := mul_le_mul_of_nonneg_left hUV (show 0≤k-1 by linarith)
      nlinarith
    · have H2 := mul_le_mul_of_nonneg_right (show k≤1 by linarith) hU.le
      linarith
  linarith

#print axioms pratt_moment_absorb_log_cost
#print axioms pratt_exception_two_exp_terms
#print axioms pratt_endpoint_budget
end
end Pratt
