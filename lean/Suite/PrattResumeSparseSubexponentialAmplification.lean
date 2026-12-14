import Suite.PrattResumeSparseTotalPropagation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped Topology
noncomputable section

private theorem log_linear_eventually_below_power (A δ ε : ℝ)
    (hA : 1≤A) (hδ : 0<δ) (he : 0<ε) :
    ∀ᶠ T : ℝ in atTop, Real.log (A*(1+T))≤ε*T^δ := by
  have lpr : 0<ε/2 := by linarith
  have a0 : 0<A := by linarith
  have Ho := (isLittleO_log_rpow_atTop hδ).bound lpr
  have Hc := (tendsto_rpow_atTop hδ).eventually_ge_atTop (Real.log (2*A)/(ε/2))
  filter_upwards [Ho,Hc,eventually_ge_atTop (1:ℝ)] with T hO hC hT
  have t0 : 0<T := by linarith
  have tp : 0<T^δ := Real.rpow_pos_of_pos t0 _
  have HP : Real.log (2*A)≤(ε/2)*T^δ := by
    simpa only [mul_comm] using (div_le_iff₀ lpr).mp hC
  have hLog := Real.log_nonneg hT
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hLog,abs_of_pos tp] at hO
  have H := Real.log_le_log
    (mul_pos a0 (by linarith : 0<1+T))
    (show A*(1+T)≤(2*A)*T by nlinarith [mul_nonneg a0.le (sub_nonneg.mpr hT)])
  rw [Real.log_mul (by positivity : (2*A:ℝ)≠0) t0.ne'] at H
  linarith

/-- Precisely the subexponential loss from at most C·T actual steps
with O(T) rows and an additional fixed polynomial prefactor. -/
theorem pratt_sparse_path_amp_eventually_below_power (A C P δ ε : ℝ)
    (hA : 1≤A) (hC : 0≤C) (hP : 0≤P) (hδ : 0<δ) (he : 0<ε) :
    ∀ᶠ T : ℝ in atTop, (A*(1+T))^(C*T+P)≤Real.exp (ε*T^(1+δ)) := by
  let B := C+P+1
  have b0 : 0<B := by dsimp [B]; linarith
  filter_upwards [log_linear_eventually_below_power A δ (ε/B) hA hδ (div_pos he b0),
    eventually_ge_atTop (1:ℝ)] with T H ht
  have t0 : 0<T := by linarith
  have at0 : 0<A*(1+T) := mul_pos (by linarith) (by linarith)
  have at1 : 1≤A*(1+T) := by
    have h := mul_le_mul_of_nonneg_right hA (by linarith : 0≤1+T)
    linarith
  rw [Real.rpow_def_of_pos at0]
  apply Real.exp_le_exp.mpr
  have hc : C*T+P≤B*T := by
    have h := mul_le_mul_of_nonneg_left ht hP
    dsimp [B]
    nlinarith
  have q := mul_le_mul H hc (by positivity : 0≤C*T+P)
    (by positivity : 0≤ε/B*T^δ)
  rw [Real.rpow_add t0,Real.rpow_one]
  exact q.trans_eq (by field_simp [b0.ne'] <;> ring)

#print axioms pratt_sparse_path_amp_eventually_below_power
end
end Pratt
