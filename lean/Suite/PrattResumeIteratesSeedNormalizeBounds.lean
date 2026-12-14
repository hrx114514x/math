import Suite.PrattResumeIteratesSeedSpreadMesh
import Suite.PrattResumeIteratesSeedCompanionKernel

namespace Pratt
open Filter Classical
open scoped Topology
noncomputable section
set_option maxHeartbeats 6000000

theorem pratt_seed_companion_G_global_band (P b Z t : ℝ) (j : ℕ)
    (hP : 1<P) (hb : 0<b) (hLo : P^b≤t) (htZ : t≤Z) (hZP : Z≤P) :
    0≤prattSeedCompanionG j Z t ∧ prattSeedCompanionG j Z t≤prattSeedSpreadG j 1 b := by
  have hP0 := zero_lt_one.trans hP
  have ht1 := (Real.one_lt_rpow hP hb).trans_le hLo
  have ht0 := zero_lt_one.trans ht1
  have hZ1 := ht1.trans_le htZ
  have hZ0 := zero_lt_one.trans hZ1
  have htL : 0<Real.log t := Real.log_pos ht1
  have hA := Real.log_le_log (Real.rpow_pos_of_pos hP0 b) hLo
  rw [Real.log_rpow hP0] at hA
  have hA' : b≤Real.log t/Real.log P := (le_div_iff₀ (Real.log_pos hP)).mpr hA
  have hZT := Real.log_le_log ht0 htZ
  have hB := Real.log_le_log hZ0 hZP
  have he := div_le_div_of_nonneg_right hB htL.le
  have he' := div_le_div_of_nonneg_left (Real.log_pos hP).le
    (mul_pos hb (Real.log_pos hP)) hA
  have eq : Real.log P/(b*Real.log P)=1/b := by field_simp [(Real.log_pos hP).ne',hb.ne'] <;> ring
  rw [eq] at he'
  have h1 : 1≤Real.log Z/Real.log t := (le_div_iff₀ htL).mpr (by simpa only [one_mul] using hZT)
  have hLog := Real.log_nonneg h1
  have hComp := Real.log_le_log (by linarith only [h1] : 0<Real.log Z/Real.log t) (he.trans he')
  unfold prattSeedCompanionG prattSeedSpreadG
  rw [one_pow]
  exact ⟨by positivity,div_le_div_of_nonneg_right (pow_le_pow_left₀ hLog hComp _) (by positivity)⟩

/-- Scalar arithmetic for the M1 finite endpoint approximation. -/
theorem pratt_seed_companion_error_normalize (V v ℓ b t : ℝ)
    (hV : 1≤V) (hb : 0<b) (hv : b*V≤v) (hℓ : b*V≤ℓ) (ht : 1≤t) :
    v^(-(1/20:ℝ))≤b^(-(1/20:ℝ))*V^(-(1/20:ℝ)) ∧
    1/ℓ≤(1/b)*V^(-(1/20:ℝ)) ∧
    1/(t*ℓ)≤(1/b)*V^(-(1/20:ℝ)) := by
  have hV0 : 0<V := by linarith
  have hBV : 0<b*V := mul_pos hb hV0
  have hℓ0 := hBV.trans_le hℓ
  have h1 := Real.rpow_le_rpow_of_nonpos hBV hv (by norm_num : (-(1/20:ℝ))≤0)
  rw [Real.mul_rpow hb.le hV0.le] at h1
  have H : 1/V≤V^(-(1/20:ℝ)) := by
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hV (by norm_num)
  have H₂ : 1/ℓ≤(1/b)*V^(-(1/20:ℝ)) := by
    calc
      _ ≤ 1/(b*V) := one_div_le_one_div_of_le hBV hℓ
      _ = (1/b)*(1/V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)
  exact ⟨h1,H₂,(one_div_le_one_div_of_le hℓ0 (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht hℓ0.le)).trans H₂⟩

#print axioms pratt_seed_companion_G_global_band
#print axioms pratt_seed_companion_error_normalize
end
end Pratt
