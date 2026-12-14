import Suite.PrattV14InfiniteBlocks

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

/-- Exact step behind the first large-link dyadic tail in pratt.tex:
    Bernoulli gives a finite descending telescoping majorant. -/
theorem pratt_power_tail_step (u x a : ℝ) (hu : 0≤u) (hx : 0<x) (ha : 0<a) (k : ℕ) :
    (k:ℝ)*a*(u^k/(x+a)^(k+1)) ≤ u^k/x^k-u^k/(x+a)^k := by
  have hxa : 0<x+a := by positivity
  have hw : 0≤a/x := by positivity
  have HB := one_add_mul_le_pow (show (-2:ℝ)≤a/x by linarith) k
  have Hpow : (1+a/x)^k=(x+a)^k/x^k := by rw [← div_pow]; congr 1; field_simp
  rw [Hpow] at HB
  have Hratio : a/(x+a)≤a/x := div_le_div_of_nonneg_left ha.le hx (by linarith)
  have H : 1+(k:ℝ)*(a/(x+a))≤(x+a)^k/x^k :=
    (add_le_add_left (mul_le_mul_of_nonneg_left Hratio (by positivity)) 1).trans HB
  have HH := mul_le_mul_of_nonneg_right H (show 0≤u^k/(x+a)^k by positivity)
  have HF : 0<(x+a)^k := pow_pos hxa _
  have HG : 0<x^k := pow_pos hx _
  have hleft : (1+(k:ℝ)*(a/(x+a)))*(u^k/(x+a)^k) =
      u^k/(x+a)^k+(k:ℝ)*a*(u^k/(x+a)^(k+1)) := by
    rw [pow_succ]
    field_simp [hxa.ne',HF.ne']
    <;> ring
  have hright : ((x+a)^k/x^k)*(u^k/(x+a)^k)=u^k/x^k := by
    field_simp [HF.ne',HG.ne'] <;> ring
  rw [hleft,hright] at HH
  linarith

theorem pratt_power_tail_finite (u a : ℝ) (hu : 0<u) (ha : 0<a) (k N : ℕ) :
    (k:ℝ)*a*(∑ j∈Finset.range N, u^k/(u+((j+1:ℕ):ℝ)*a)^(k+1)) ≤
    1-u^k/(u+(N:ℝ)*a)^k := by
  induction N with
  | zero => simp [div_self (pow_ne_zero _ hu.ne')]
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add]
    have hs := pratt_power_tail_step u (u+(n:ℝ)*a) a hu.le (by positivity) ha k
    have he : u+(n:ℝ)*a+a=u+((n+1:ℕ):ℝ)*a := by push_cast; ring
    rw [he] at hs
    exact (add_le_add ih hs).trans_eq (by ring)

theorem pratt_power_tail_bound (u a : ℝ) (hu : 0<u) (ha : 0<a) (k N : ℕ) (hk : 0<k) :
    (∑ j∈Finset.range N, u^k/(u+((j+1:ℕ):ℝ)*a)^(k+1)) ≤ 1/((k:ℝ)*a) := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (pratt_power_tail_finite u a hu ha k N).trans (sub_le_self _ (by positivity))

#print axioms pratt_power_tail_finite
#print axioms pratt_power_tail_bound
end
end Pratt
