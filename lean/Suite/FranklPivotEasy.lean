import Suite.FranklPivotPrice
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace FranklPivotPrice
open Real
open scoped Classical

theorem harmonic_one_lt_three_quarters : harmonic 1 < 3/4 := by
  let E := exp (harmonic 1 / 2)
  have hE : 0 < E := exp_pos _
  have hsq : E^2 = 2 := by
    dsimp [E, harmonic]
    rw [pow_two, ← exp_add, add_halves, exp_log (by norm_num)]
    norm_num
  have hE' : E < 3/2 := by nlinarith
  have ht := terminal_exp_bound (k := 1) (by norm_num)
  change (1+1) * harmonic 1 ≤ E at ht
  linarith

theorem harmonic_le_inv {k : ℝ} (hk : 0 < k) : harmonic k ≤ 1/k := by
  have hx : 0 < (k+1)/k := by positivity
  have he : (k+1)/k - 1 = 1/k := by field_simp
  simpa [harmonic, he] using log_le_sub_one_of_pos hx

theorem regular_linear_coeff {m k : ℝ} (hm : 4 ≤ m) (hk : k=1 ∨ 2 ≤ k)
    (hkm : k ≤ m-2) : harmonic k ≤ (m-k)/m := by
  have hm' : 0 < m := by linarith
  rcases hk with rfl | hk
  · have hl := harmonic_one_lt_three_quarters.le
    apply hl.trans
    apply (le_div_iff₀ hm').mpr
    linarith
  · apply (harmonic_le_inv (by linarith : 0 < k)).trans
    have hk' : 0 < k := by linarith
    apply (div_le_div_iff₀ hk' hm').mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ m-k-2 by linarith)]

/-- Convexity of negative log gives the precise scaling comparison needed for
the two linear branch cut-offs in chains/exact.md §2 and §3. -/
theorem neglog_scale {s c : ℝ} (hs : 0 < s) (hsc : s ≤ c) (hc : c < 1) :
    (c/s) * (- log (1-s)) ≤ - log (1-c) := by
  have hp : 0 < c := hs.trans_le hsc
  have hp' : 0 ≤ s/c := by positivity
  have hpd : s/c ≤ 1 := (div_le_one hp).mpr hsc
  have hd : 0 ≤ 1-s/c := by linarith
  have e : (s/c)*(1-c) + (1-s/c)*1 = 1-s := by field_simp; ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1-c ∈ Set.Ioi (0:ℝ) from by simpa)
    (show (1:ℝ) ∈ Set.Ioi 0 from by norm_num) hp' hd (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero] at h
  rw [e] at h
  have hcs : 0 ≤ c/s := by positivity
  have he : (c/s)*(s/c * log (1-c)) = log (1-c) := by
    field_simp <;> ring
  have hh := mul_le_mul_of_nonneg_left h hcs
  rw [he] at hh
  linarith

theorem charge_eq_linear_of_log {m k c : ℝ}
    (h : harmonic k * c ≤ ((m-k)/m)*(-log (1-c))) :
    charge m k c = harmonic k * c := by
  unfold charge
  split_ifs 
  · rfl
  · exact min_eq_left h

theorem charge_regular_linear {m k c : ℝ} (hm : 4 ≤ m) (hk : k=1 ∨ 2 ≤ k)
    (hkm : k ≤ m-2) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    charge m k c = harmonic k * c := by
  by_cases h1 : c=1
  · simp [charge,h1]
  have hcp : 0 < 1-c := sub_pos.mpr (lt_of_le_of_ne hc1 h1)
  have hlog : c ≤ -log (1-c) := by linarith [log_le_sub_one_of_pos hcp]
  have hcoeff := regular_linear_coeff hm hk hkm
  have hπ : 0 ≤ (m-k)/m := div_nonneg (by linarith) (by linarith)
  apply charge_eq_linear_of_log
  exact (mul_le_mul_of_nonneg_right hcoeff hc).trans (mul_le_mul_of_nonneg_left hlog hπ)

theorem charge_terminal_linear {m c : ℝ} (hm : 1 < m) (hmc : 1/m ≤ c) (hc : c ≤ 1) :
    charge m (m-1) c = harmonic (m-1) * c := by
  by_cases h1 : c=1
  · simp [charge, h1]
  have hml : 0 < m := by linarith
  have hex : 1 - 1/m = (m-1)/m := by field_simp
  have hh : -log (1 - 1/m) = harmonic (m-1) := by
    rw [hex, harmonic, show m-1+1=m by ring,
      log_div (by linarith : m-1 ≠ 0) hml.ne',
      log_div hml.ne' (by linarith : m-1 ≠ 0)]
    ring
  have h := neglog_scale (s := 1/m) (by positivity) hmc (lt_of_le_of_ne hc h1)
  rw [hh, div_div_eq_mul_div, div_one] at h
  apply charge_eq_linear_of_log
  rw [show m-(m-1)=1 by ring]
  rw [one_div, ← div_eq_inv_mul]
  apply (le_div_iff₀ hml).mpr
  nlinarith


theorem first3_cutoff_numeric : (3/2 : ℝ) * harmonic 1 ≤ -10*log (9/10) := by
  have hRat : (2:ℝ)^3 ≤ ((10:ℝ)/9)^20 := by norm_num
  have hl := Real.log_le_log (by positivity) hRat
  rw [Real.log_pow, Real.log_pow, Real.log_div (by norm_num : (10:ℝ) ≠ 0)
    (by norm_num : (9:ℝ) ≠ 0)] at hl
  rw [harmonic, show ((1:ℝ)+1)/1=2 by norm_num,
    Real.log_div (by norm_num : (9:ℝ) ≠ 0) (by norm_num : (10:ℝ) ≠ 0)]
  norm_num at hl ⊢
  linarith

theorem charge_first3_linear {c : ℝ} (hc₀ : 1/10 ≤ c) (hc : c ≤ 1) :
    charge 3 1 c = harmonic 1 * c := by
  by_cases h1 : c=1
  · simp [charge, h1]
  have h := neglog_scale (s := 1/10) (by norm_num) hc₀ (lt_of_le_of_ne hc h1)
  have hpos : 0 ≤ c := by linarith
  have hh := mul_le_mul_of_nonneg_right first3_cutoff_numeric hpos
  apply charge_eq_linear_of_log
  norm_num at h ⊢
  nlinarith

/-- Scaling of harmonic prices used to remove a tight prefix in §2,
equation (4), proved for real parameters covering every positive index. -/
theorem suffix_charge_scale {m i k c : ℝ} (hk : 0 ≤ k) (hki : k < i)
    (him : i+1 ≤ m) (hc : 0 ≤ c) :
    m * charge m i c ≤ (m-k) * charge (m-k) (i-k) c := by
  have h0 : 0 < i-k := sub_pos.mpr hki
  have hip : 0 < i := by linarith
  have hm : 0 < m := by linarith
  have hmk : 0 < m-k := by linarith
  let a := i-k+1
  let b := i+1
  have ha : 1 < a := by dsimp [a]; linarith
  have hb : 1 < b := by dsimp [b]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hsa : 0 < 1/a := by positivity
  have hsb : 0 < 1/b := by positivity
  have hab' : 1/b ≤ 1/a := by
    exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by simpa)
  have haa : 1/a < 1 := (div_lt_one (by linarith)).mpr ha
  have hr := neglog_scale hsb hab' haa
  have hs (x : ℝ) (hx : 0 < x) : -log (1-1/(x+1)) = harmonic x := by
    have hx' : 0 < x+1 := by positivity
    have he : 1-1/(x+1) = x/(x+1) := by field_simp
    rw [he,harmonic,log_div hx.ne' hx'.ne',log_div hx'.ne' hx.ne']
    ring
  have he : (1/a)/(1/b)=b/a := by field_simp
  dsimp [a,b] at hr he
  rw [hs _ hip, hs _ h0, he] at hr
  change b/a * harmonic i ≤ harmonic (i-k) at hr
  have hcoeff : m ≤ (m-k)*(b/a) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by linarith : 0 < a)).mpr
    have hmul := mul_nonneg hk (show 0 ≤ m-i-1 by linarith)
    dsimp [a,b]
    nlinarith
  have hlinear : m * (harmonic i*c) ≤ (m-k) * (harmonic (i-k)*c) := by
    have h₁ := mul_le_mul_of_nonneg_right hcoeff (harmonic_pos hip).le
    have h₂ := mul_le_mul_of_nonneg_left hr hmk.le
    have h₃ : m*harmonic i ≤ (m-k)*harmonic (i-k) := by linarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h₃ hc
  have hlog : m * (((m-i)/m)*(-log (1-c))) =
      (m-k) * ((((m-k)-(i-k))/(m-k))*(-log (1-c))) := by
    field_simp
    <;> ring
  unfold charge
  split_ifs
  · exact hlinear
  · rw [mul_min_of_nonneg _ _ hm.le, mul_min_of_nonneg _ _ hmk.le, ← hlog]
    exact min_le_min_right _ hlinear


end FranklPivotPrice

#print axioms FranklPivotPrice.charge_regular_linear
#print axioms FranklPivotPrice.charge_terminal_linear
#print axioms FranklPivotPrice.charge_first3_linear

#print axioms FranklPivotPrice.suffix_charge_scale
