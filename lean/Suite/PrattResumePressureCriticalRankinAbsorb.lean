import Suite.PrattResumePressureCriticalAbscissa

namespace Pratt
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1900000

/-- Quantitative form of the error absorption in the source's choice
of the Rankin parameter. The two logarithmic scale estimates are
the only premises needed at this point. -/
theorem pratt_rankin_power_to_exponential (ρ η d ε L u : ℝ) (j : ℕ)
    (hρ : η≤ρ) (hu : 0<u) (hj : 0<j)
    (h₁ : (ρ-η)*(L-Real.log u)≤ε*L/2)
    (h₂ : 2+Real.log u-Real.log (j:ℝ)≤(d+ε/2)*L) :
    u^(-(ρ-η)*(j:ℝ))*(Real.exp 2*u/(j:ℝ))^j≤
      Real.exp (-(ρ-η-d-ε)*(j:ℝ)*L) := by
  have hjR : 0<(j:ℝ) := by exact_mod_cast hj
  have V : 0<Real.exp 2*u/(j:ℝ) := by positivity
  rw [Real.rpow_def_of_pos hu,←Real.rpow_natCast,Real.rpow_def_of_pos V,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div (mul_ne_zero (Real.exp_ne_zero _) hu.ne') hjR.ne',
    Real.log_mul (Real.exp_ne_zero _) hu.ne',Real.log_exp]
  have H : -(ρ-η)*Real.log u+(2+Real.log u-Real.log (j:ℝ))≤
      -(ρ-η-d-ε)*L := by linarith only [h₁,h₂]
  have E := mul_le_mul_of_nonneg_left H hjR.le
  linarith only [show Real.log u * (-(ρ-η)*(j:ℝ)) +
    (2+Real.log u-Real.log (j:ℝ))*(j:ℝ) =
    (j:ℝ)*(-(ρ-η)*Real.log u+(2+Real.log u-Real.log (j:ℝ))) by ring,
    show -(ρ-η-d-ε)*(j:ℝ)*L=(j:ℝ)*(-(ρ-η-d-ε)*L) by ring,E]

/-- Real λ_A lower bound from an eventual genuine seed estimate with
an arbitrary explicit subexponential multiplier. No inference
between λ_A and the actual moment boundary is made here. -/
theorem pratt_critical_lambda_ge_seed_budget (A t : ℝ) (M : ℕ→ℝ)
    (HM : ∀ h,0<M h)
    (hM : Tendsto (fun h : ℕ=>Real.log (M h)/(h:ℝ)) atTop (𝓝 0))
    (HB : ∀ᶠ h : ℕ in atTop, prattCriticalSeedMass A h≤M h*Real.exp (-t*(h:ℝ))) :
    (t:EReal)≤prattCriticalLambda A := by
  have step (ε : ℝ) (hε : 0<ε) : ((t-ε:ℝ):EReal)≤prattCriticalLambda A := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [HB,eventually_ge_atTop (1:ℕ),hM.eventually (gt_mem_nhds hε)] with h hB hh hSmall
    by_cases hz : prattCriticalSeedMass A h=0
    · simp [prattCriticalRate,hz]
    have B0 : 0≤prattCriticalSeedMass A h := by
      unfold prattCriticalSeedMass
      exact Finset.sum_nonneg (fun _ _=>by positivity)
    have Bp : 0<prattCriticalSeedMass A h := B0.lt_of_ne (fun E=>hz E.symm)
    have hp : 0<(h:ℝ) := by exact_mod_cast (show 0<h from hh)
    have H := Real.log_le_log Bp hB
    rw [Real.log_mul (HM h).ne' (Real.exp_ne_zero _),Real.log_exp] at H
    have L := (div_le_div_of_nonneg_right H hp.le)
    rw [add_div,mul_div_cancel_right₀ _ hp.ne'] at L
    change Real.log (M h)/(h:ℝ)<ε at hSmall
    rw [prattCriticalRate,if_neg hz,neg_div]
    exact_mod_cast (show t-ε≤ -(Real.log (prattCriticalSeedMass A h)/(h:ℝ)) by linarith only [L,hSmall])
  apply le_of_forall_lt_imp_le_of_dense
  intro z hz
  cases z using EReal.rec with
  | bot => exact bot_le
  | top => exact (not_lt_of_ge le_top hz).elim
  | coe r =>
    have ht' : r<t := by exact_mod_cast hz
    simpa only [show t-(t-r)=r by ring] using step (t-r) (sub_pos.mpr ht')

/-- Using the original identification of the two abscissae as an
explicit premise, the real seed estimate transfers to the moment
abscissa too. This does not assume an equality in the previous lemma. -/
theorem pratt_critical_moment_boundary_ge_seed_budget (A t : ℝ) (M : ℕ→ℝ)
    (Hcritical : prattCriticalLambda A=prattExponentialMomentBoundary)
    (HM : ∀ h,0<M h)
    (hM : Tendsto (fun h : ℕ=>Real.log (M h)/(h:ℝ)) atTop (𝓝 0))
    (HB : ∀ᶠ h : ℕ in atTop, prattCriticalSeedMass A h≤M h*Real.exp (-t*(h:ℝ))) :
    (t:EReal)≤prattExponentialMomentBoundary := by
  rw [←Hcritical]
  exact pratt_critical_lambda_ge_seed_budget A t M HM hM HB

#print axioms pratt_rankin_power_to_exponential
#print axioms pratt_critical_lambda_ge_seed_budget
#print axioms pratt_critical_moment_boundary_ge_seed_budget
end
end Pratt
