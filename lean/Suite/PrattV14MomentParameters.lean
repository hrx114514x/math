import Suite.PrattV14SourceGeometricSieve

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

theorem pratt_moment_k_bound (ℓ v H : ℝ) (hv : 0<v) (hH : 0<H) (hHmax : H≤ℓ/4) :
    let k := ⌈1000*H/v⌉₊
    0<k ∧ (k:ℝ)*v≤v+250*ℓ ∧ 1000*H≤(k:ℝ)*v := by
  dsimp
  let x := 1000*H/v
  let k := ⌈x⌉₊
  have hx : 0<x := by dsimp [x]; positivity
  have hk : x≤(k:ℝ) := Nat.le_ceil x
  have hk' : (k:ℝ)<x+1 := Nat.ceil_lt_add_one hx.le
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast hx.trans_le hk
  · have HH := mul_le_mul_of_nonneg_right hk'.le hv.le
    have HE : (x+1)*v=1000*H+v := by unfold x; field_simp [hv.ne'] <;> ring
    rw [HE] at HH
    linarith
  · exact (div_le_iff₀ hv).mp hk

/-- The explicit source cutoff satisfies v/2016 ≤ log Z ≤ ℓ/(8k).
    In particular Z^(4k)≤exp(ℓ/2) by the actual chosen cutoff. -/
theorem pratt_moment_cutoff_bounds (ℓ U v H : ℝ) (hU : 0<U) (hVU : U≤v)
    (hV : v≤2*ℓ) (hH : 0<H) (hHmax : H≤ℓ/4) :
    let k := ⌈1000*H/v⌉₊
    let w := 1+Real.log (v/U)
    let logZ := min (ℓ/(8*(k:ℝ))) (v*w^2)
    v/2016≤logZ ∧ logZ≤ℓ/(8*(k:ℝ)) ∧
      Real.exp logZ^(4*k)≤Real.exp (ℓ/2) := by
  dsimp
  let k := ⌈1000*H/v⌉₊
  let w := 1+Real.log (v/U)
  let z := min (ℓ/(8*(k:ℝ))) (v*w^2)
  change v/2016≤z ∧ z≤ℓ/(8*(k:ℝ)) ∧ Real.exp z^(4*k)≤Real.exp (ℓ/2)
  have hv : 0<v := hU.trans_le hVU
  obtain ⟨hk,hK,_⟩ := pratt_moment_k_bound ℓ v H hv hH hHmax
  have hkp : (0:ℝ)<(k:ℝ) := by exact_mod_cast hk
  have hw : 1≤w := by
    dsimp [w]
    have hLog := Real.log_nonneg ((le_div_iff₀ hU).mpr (by simpa using hVU))
    linarith
  have hZ : z≤ℓ/(8*(k:ℝ)) := min_le_left _ _
  refine ⟨le_min ?_ ?_,hZ,?_⟩
  · apply (le_div_iff₀ (by positivity : 0<8*(k:ℝ))).mpr
    change (k:ℝ)*v≤_ at hK
    linarith
  · have H1 : 1≤w^2 := by nlinarith
    have H2 := mul_le_mul_of_nonneg_left H1 hv.le
    exact (show v/2016≤v by linarith).trans (by simpa using H2)
  · rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have HH := (le_div_iff₀ (show (0:ℝ)<8*(k:ℝ) by positivity)).mp hZ
    push_cast
    linarith

/-- Elementary uniform substitute for the asymptotic
    (1+log x)^2/x→0 used to absorb the conductor-pattern loss. -/
theorem pratt_log_square_ratio_le (x : ℝ) (hx : 1≤x) :
    (1+Real.log x)^2/x ≤ 16/Real.sqrt x := by
  let s := Real.sqrt x
  let t := Real.sqrt s
  have hs1 : 1≤s := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hx)
  have ht1 : 1≤t := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hs1)
  have hs : 0<s := by linarith
  have ht : 0<t := by linarith
  have Hlog : Real.log x=4*Real.log t := by
    have H1 : t^2=s := Real.sq_sqrt hs.le
    have H2 : s^2=x := Real.sq_sqrt (by linarith)
    have HH : t^4=x := by rw [show (4:ℕ)=2*2 by decide,pow_mul,H1,H2]
    rw [← HH,Real.log_pow]
    norm_num
  have HH := Real.log_le_sub_one_of_pos ht
  have HB : 1+Real.log x≤4*t := by rw [Hlog]; linarith
  have hB0 : 0≤1+Real.log x := by linarith [Real.log_nonneg hx]
  have Hsq : (1+Real.log x)^2 ≤ 16*s := by
    have HS := pow_le_pow_left₀ hB0 HB 2
    have HE : (4*t)^2=16*s := by rw [mul_pow,Real.sq_sqrt hs.le]; norm_num
    exact HS.trans_eq HE
  change _ ≤ 16/s
  apply (le_div_iff₀ hs).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by linarith : 0<x)).mpr
  have Hs := Real.sq_sqrt (show 0≤x by linarith)
  nlinarith [mul_le_mul_of_nonneg_right Hsq hs.le]

#print axioms pratt_moment_cutoff_bounds
#print axioms pratt_log_square_ratio_le
end
end Pratt
