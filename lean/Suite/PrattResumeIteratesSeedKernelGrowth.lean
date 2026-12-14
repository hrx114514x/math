import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

namespace Pratt
open scoped Topology BigOperators
open Filter Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Elementary factorial upper bound with the exact e-rate needed
in the manuscript's fixed K spread kernel; no imported Stirling axiom. -/
theorem pratt_seed_log_factorial_upper (n : ℕ) (hn : 1≤n) :
    Real.log (n.factorial:ℝ)≤(n:ℝ)*Real.log (n:ℝ)-(n:ℝ)+1+Real.log (n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hs : (0:ℝ)<(n:ℝ)+1 := by positivity
    have H := Real.log_le_sub_one_of_pos (div_pos hn0 hs)
    rw [Real.log_div hn0.ne' hs.ne'] at H
    have H' := (le_div_iff₀ hs).mp (show Real.log (n:ℝ)-Real.log ((n:ℝ)+1)+1≤(n:ℝ)/((n:ℝ)+1) by linarith only [H])
    have hNz : (n.factorial:ℝ)≠0 := by exact_mod_cast n.factorial_ne_zero
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul hs.ne' hNz]
    nlinarith only [ih,H']

/-- With K=n+1 and a fixed w, the true one-endpoint kernel after
the e^(−γKw) Jacobian factor grows without bound precisely under
the strict phase inequality used to choose the two spreads. -/
theorem pratt_seed_spread_kernel_growth (θ γ w : ℝ)
    (hθ : 0<θ) (hα : 0<w+Real.log θ)
    (hβ : 0<1+Real.log (w+Real.log θ)-γ*w) :
    Tendsto (fun n : ℕ=>Real.exp (-γ*((n:ℝ)+1)*w)*
      (((n:ℝ)+1)*(w+Real.log θ))^n/(n.factorial:ℝ)) atTop atTop := by
  let α := w+Real.log θ
  let β := 1+Real.log α-γ*w
  let F := fun n : ℕ => Real.exp (-γ*((n:ℝ)+1)*w)*(((n:ℝ)+1)*α)^n/(n.factorial:ℝ)
  have hβ2 : 0<β/2 := by dsimp [β,α]; linarith
  have hNat : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := (Real.isLittleO_log_id_atTop.comp_tendsto hNat).bound hβ2
  have hInf : Tendsto (fun n : ℕ=>(β/2)*(n:ℝ)-(γ*w+1)) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      ((hNat.const_mul_atTop hβ2).atTop_add tendsto_const_nhds)
  have hInf' := Real.tendsto_exp_atTop.comp hInf
  apply tendsto_atTop_mono' atTop _ hInf'
  filter_upwards [hLog,eventually_ge_atTop (1:ℕ)] with n hL hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hs : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hlog : Real.log (n:ℝ)≤(β/2)*(n:ℝ) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_of_nonneg (Real.log_nonneg hn1),
      Real.norm_of_nonneg hn0.le] using hL
  have hF : 0<F n := by dsimp [F]; positivity
  change Real.exp (β/2*(n:ℝ)-(γ*w+1))≤F n
  apply (Real.le_log_iff_exp_le hF).mp
  have hFac := pratt_seed_log_factorial_upper n hn
  have hLs : Real.log (n:ℝ)≤Real.log ((n:ℝ)+1) :=
    Real.log_le_log hn0 (by linarith)
  have hMul := mul_le_mul_of_nonneg_left hLs hn0.le
  have hf : 0<(n.factorial:ℝ) := by positivity
  dsimp [F]
  rw [Real.log_div (by positivity) hf.ne',Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp,Real.log_pow,Real.log_mul hs.ne' hα.ne']
  dsimp [β]
  nlinarith only [hFac,hMul,hlog]

#print axioms pratt_seed_spread_kernel_growth
end
end Pratt
