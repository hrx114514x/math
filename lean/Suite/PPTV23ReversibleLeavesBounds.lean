import Suite.PPTV23PoissonMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LeanSuite.PPTSlot
open scoped BigOperators
open MeasureTheory Set
noncomputable section

def leafExcursionShort (K : ℝ) (mu : ℝ) (l : ℕ) (τ : ℝ) : ℝ :=
  Real.exp ((2*K-mu)*τ)*(1-τ)^(l+1)/(l+1:ℕ)

theorem short_excursion_log_gap (τ : ℝ) (lo : 1/4≤τ) (hi : τ≤1/3) :
    (1:ℝ)/8≤2*τ+Real.log (1-τ) := by
  have pos : 0<1-τ := by linarith
  have lh := Real.one_sub_inv_le_log_of_pos pos
  have e : (1-τ)⁻¹≤1+(3/2)*τ := by
    rw [← one_div]
    apply (div_le_iff₀ pos).mpr
    have t : 0≤τ*(1/3-τ) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  linarith

theorem leaf_short_uniform_lower (K l : ℕ) (mu : ℝ) (pos : 0<K) (ll : l<K) (mu0 : 0≤mu)
    (τ : ℝ) (lo : 1/4≤τ) (hi : τ≤1/3) :
    Real.exp ((K:ℝ)/8-mu/3)/(K:ℝ) ≤ leafExcursionShort K mu l τ := by
  have k0 : 0<(K:ℝ) := by exact_mod_cast pos
  have τpos : 0<1-τ := by linarith
  have τone : 1-τ≤1 := by linarith
  have e : (1-τ)^K≤(1-τ)^(l+1) := pow_le_pow_of_le_one τpos.le τone ll
  have exp_bound : Real.exp ((K:ℝ)/8-mu/3)≤Real.exp ((2*(K:ℝ)-mu)*τ)*(1-τ)^K := by
    rw [← Real.exp_log τpos,← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (short_excursion_log_gap τ lo hi) k0.le
    have qq := mul_le_mul_of_nonneg_left hi mu0
    nlinarith
  have pos' : 0<((l+1:ℕ):ℝ) := by positivity
  have lkr : ((l+1:ℕ):ℝ)≤(K:ℝ) := by exact_mod_cast ll
  unfold leafExcursionShort
  calc
    _ ≤ (Real.exp ((2*(K:ℝ)-mu)*τ)*(1-τ)^K)/(K:ℝ) :=
      div_le_div_of_nonneg_right exp_bound k0.le
    _ ≤ (Real.exp ((2*(K:ℝ)-mu)*τ)*(1-τ)^(l+1))/(K:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (Real.exp_nonneg _)) k0.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) pos' lkr

theorem leaf_short_uniform_integral (K l : ℕ) (mu : ℝ) (pos : 0<K) (ll : l<K) (mu0 : 0≤mu) :
    (1:ℝ)/12*(Real.exp ((K:ℝ)/8-mu/3)/(K:ℝ)) ≤
      ∫ τ in (1/4:ℝ)..(1/3:ℝ),leafExcursionShort K mu l τ := by
  have size : (1/4:ℝ)≤1/3 := by norm_num
  have cont : Continuous (leafExcursionShort K mu l) := by unfold leafExcursionShort; fun_prop
  have v := intervalIntegral.integral_mono_on (μ:=volume) size
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => Real.exp ((K:ℝ)/8-mu/3)/(K:ℝ)) volume (1/4) (1/3))
    (cont.intervalIntegrable _ _) (fun τ ht => leaf_short_uniform_lower K l mu pos ll mu0 τ ht.1 ht.2)
  convert v using 1
  rw [intervalIntegral.integral_const]
  norm_num [smul_eq_mul]

/-- Long-direction integrand estimate for total leaf residence u. -/
theorem leaf_long_integrand_le_one (m lam mu u : ℝ) (n j : ℕ)
    (mp : 0<m) (u0 : 0≤u) (um : u≤m) (rate : lam-mu≤(n:ℝ)/m) :
    Real.exp ((lam-mu)*u)*(1-u/m)^(n+j)≤1 := by
  by_cases he : u=m
  · subst u
    by_cases hn : n+j=0
    · have nn : n=0 := by omega
      simp only [hn,pow_zero,mul_one]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simpa [nn] using rate) mp.le)
    · simp [mp.ne',zero_pow hn]
  · have pu : 0<1-u/m := sub_pos.mpr ((div_lt_iff₀ mp).mpr (by simpa using lt_of_le_of_ne um he))
    rw [← Real.exp_log pu,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
    have log := Real.log_le_sub_one_of_pos pu
    have log' : Real.log (1-u/m)≤-(u/m) := by linarith
    have ru := mul_le_mul_of_nonneg_right rate u0
    have log'' := mul_le_mul_of_nonneg_left log' (Nat.cast_nonneg (n+j))
    rw [Nat.cast_add] at log'' ⊢
    have pp := mul_nonneg (Nat.cast_nonneg j : (0:ℝ)≤j) (div_nonneg u0 mp.le)
    simp only [div_eq_mul_inv] at ru log'' pp ⊢
    nlinarith [ru,log'',pp]

#print axioms leaf_short_uniform_integral
#print axioms leaf_long_integrand_le_one
end
end LeanSuite.PPTSlot
