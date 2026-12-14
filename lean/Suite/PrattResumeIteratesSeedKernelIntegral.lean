import Suite.PrattResumeIteratesSeedKernelGrowth
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace Pratt
open Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option maxHeartbeats 5500000

/-- Actual source integral is unbounded along K=n+1 on a fixed
strict w-interval where the endpoint phase is positive. This uses
the true kernel G, not a constant replacement in the conclusion. -/
theorem pratt_seed_spread_integral_growth (θ γ w₁ w₂ : ℝ)
    (hθ : 0<θ) (hγ : 0<γ) (hw : w₁<w₂)
    (hα : 0<w₁+Real.log θ)
    (hβ : 0<1+Real.log (w₁+Real.log θ)-γ*w₁) :
    Tendsto (fun n : ℕ=>∫ u : ℝ in Real.exp (-((n:ℝ)+1)*w₂)..Real.exp (-((n:ℝ)+1)*w₁),
      u^(γ-1)*((Real.log (θ^(n+1)/u))^n/(n.factorial:ℝ))) atTop atTop := by
  let F (n : ℕ) := Real.exp (-γ*((n:ℝ)+1)*w₁)*(((n:ℝ)+1)*(w₁+Real.log θ))^n/(n.factorial:ℝ)
  have hInf := (pratt_seed_spread_kernel_growth θ γ w₁ hθ hα hβ).const_mul_atTop
    (show (0:ℝ)<1/(2*γ) by positivity)
  apply tendsto_atTop_mono' atTop _ hInf
  let Δ := γ*(w₂-w₁)
  have hΔ : 0<Δ := mul_pos hγ (sub_pos.mpr hw)
  have H : Tendsto (fun n : ℕ=>Δ*(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hΔ
  filter_upwards [H.eventually_ge_atTop (Real.log 2)] with n hN
  let K := (n:ℝ)+1
  let a := Real.exp (-K*w₁)
  let b := Real.exp (-K*w₂)
  let J := (K*(w₁+Real.log θ))^n/(n.factorial:ℝ)
  have hK : 0<K := by dsimp [K]; positivity
  have hJ : 0≤J := by dsimp [J]; positivity
  have hb : 0<b := Real.exp_pos _
  have ha : 0<a := Real.exp_pos _
  have hba : b≤a := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hK.le (sub_nonneg.mpr hw.le)]
  have ht (u : ℝ) (hu : u∈[[b,a]]) : 0<u := hb.trans_le ((uIcc_of_le hba ▸ hu).1)
  have hRp : ContinuousOn (fun u : ℝ=>u^(γ-1)) [[b,a]] :=
    continuousOn_id.rpow_const (fun u hu=>Or.inl (ht u hu).ne')
  have hLog : ContinuousOn (fun u : ℝ=>Real.log (θ^(n+1)/u)) [[b,a]] :=
    (continuousOn_const.div continuousOn_id (fun u hu=>(ht u hu).ne')).log
      (fun u hu=>div_ne_zero (pow_ne_zero _ hθ.ne') (ht u hu).ne')
  have hG : ContinuousOn (fun u : ℝ=>(Real.log (θ^(n+1)/u))^n/(n.factorial:ℝ)) [[b,a]] :=
    (hLog.pow _).div_const _
  have hInt := intervalIntegral.integral_mono_on (μ:=volume) hba
     ((continuousOn_const.mul hRp).intervalIntegrable) ((hRp.mul hG).intervalIntegrable)
     (f:=fun u : ℝ=>J*u^(γ-1))
     (g:=fun u : ℝ=>u^(γ-1)*((Real.log (θ^(n+1)/u))^n/(n.factorial:ℝ))) ?_
  · -- express the lower integral in closed form and compare the two endpoints
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith only [hγ]))] at hInt
    rw [show γ-1+1=γ by ring] at hInt
    let E := Real.exp (-γ*K*w₁)
    let E' := Real.exp (-γ*K*w₂)
    have haE : a^γ=E := by
      rw [Real.rpow_def_of_pos ha]
      dsimp [a,E]
      rw [Real.log_exp]
      congr 1
      ring
    have hbE : b^γ=E' := by
      rw [Real.rpow_def_of_pos hb]
      dsimp [b,E']
      rw [Real.log_exp]
      congr 1
      ring
    rw [haE,hbE] at hInt
    have hE : E'=E*Real.exp (-Δ*K) := by
      dsimp [E',E,Δ]
      rw [←Real.exp_add]
      congr 1
      ring
    have hDK : Real.log 2≤Δ*K := by
      change Real.log 2≤Δ*(n:ℝ) at hN
      have h₀ : 0≤Δ := hΔ.le
      dsimp [K]
      linarith only [hN,h₀]
    have hSmall : Real.exp (-Δ*K)≤1/2 := by
      rw [show -Δ*K=-(Δ*K) by ring,Real.exp_neg]
      have hd := Real.exp_le_exp.mpr hDK
      rw [Real.exp_log (by norm_num)] at hd
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hd
    have hEhalf : E'≤E/2 := by
      rw [hE]
      have h := mul_le_mul_of_nonneg_left hSmall (show 0≤E by positivity)
      linarith only [h]
    have hc : E/(2*γ)≤(E-E')/γ := by
      have he : E/(2*γ)=(E/2)/γ := by rw [div_div]
      rw [he]
      exact div_le_div_of_nonneg_right (by linarith only [hEhalf]) hγ.le
    change (1/(2*γ))*F n≤_
    have HH := (mul_le_mul_of_nonneg_left hc hJ).trans hInt
    convert HH using 1
    dsimp [F,J,E,K]
    ring
  · intro u hu
    have hu' : u∈[[b,a]] := uIcc_of_le hba ▸ hu
    have hlog := Real.log_le_log (ht u hu') hu.2
    have hR : K*(w₁+Real.log θ)≤Real.log (θ^(n+1)/u) := by
      rw [Real.log_div (pow_ne_zero _ hθ.ne') (ht u hu').ne',Real.log_pow,Nat.cast_succ]
      dsimp [a] at hlog
      rw [Real.log_exp] at hlog
      dsimp [K] at *
      nlinarith only [hlog]
    have hPow := pow_le_pow_left₀ (show 0≤K*(w₁+Real.log θ) by positivity) hR n
    have hD := div_le_div_of_nonneg_right hPow (show 0≤(n.factorial:ℝ) by positivity)
    simpa only [J,mul_comm _ (u^(γ-1))] using
      mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg (ht u hu').le (γ-1))

#print axioms pratt_seed_spread_integral_growth
end
end Pratt
