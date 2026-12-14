import Suite.PrattResumePressureCriticalMomentBound

namespace Pratt
open Filter
open scoped Topology
noncomputable section

/-- No distribution input: a finite genuine prime-height moment gives
the lower bound λ_A≥t for every fixed cutoff exponent. -/
theorem pratt_critical_lambda_ge_moment (A t σ : ℝ) (ht : 0≤t) (hσ : 0≤σ)
    (hs : Summable (prattCriticalMomentTerm t σ)) :
    (t:EReal)≤prattCriticalLambda A := by
  let M := max 1 (prattCriticalMoment t σ)
  have hM : 0<M := (by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)
  have hpos (x : ℝ) (hx : 0<x) : 0<(x^A)^σ :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx _) _
  have hlog : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hC : Tendsto (fun x : ℝ => Real.log M/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsum : Tendsto (fun x : ℝ => Real.log M/x+(σ*A)*(Real.log x/x)) atTop (𝓝 0) := by
    simpa using hC.add (tendsto_const_nhds.mul hlog :
      Tendsto (fun x : ℝ => (σ*A)*(Real.log x/x)) atTop (𝓝 ((σ*A)*0)))
  have hstep (ε : ℝ) (hε : 0<ε) :
      ((t-ε:ℝ):EReal)≤prattCriticalLambda A := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (1:ℕ),
      (hsum.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε)] with h hh hsmall
    by_cases hz : prattCriticalSeedMass A h=0
    · simp [prattCriticalRate,hz]
    rw [prattCriticalRate,if_neg hz]
    have B0 : 0≤prattCriticalSeedMass A h := by
      unfold prattCriticalSeedMass
      exact Finset.sum_nonneg (fun _ _=>by positivity)
    have Bp : 0<prattCriticalSeedMass A h := B0.lt_of_ne (fun e => hz e.symm)
    have hp0 : 0<(h:ℝ) := by exact_mod_cast (show 0<h from hh)
    have hB : prattCriticalSeedMass A h ≤ (Real.exp (-(t*h))*((h:ℝ)^A)^σ)*M :=
      (prattCriticalSeedMass_le_moment A t σ h hh ht hσ hs).trans
      (mul_le_mul_of_nonneg_left (le_max_right 1 (prattCriticalMoment t σ)) (by positivity : 0≤Real.exp (-(t*h))*((h:ℝ)^A)^σ))
    have hL := Real.log_le_log Bp hB
    rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (hpos _ hp0).ne') hM.ne',
      Real.log_mul (Real.exp_ne_zero _) (hpos _ hp0).ne',
      Real.log_exp,Real.log_rpow (Real.rpow_pos_of_pos hp0 _),Real.log_rpow hp0] at hL
    have hL' := (div_le_div_of_nonneg_right hL hp0.le)
    have right :
        (-(t*(h:ℝ))+σ*(A*Real.log (h:ℝ))+Real.log M)/(h:ℝ)=
          -t+(Real.log M/(h:ℝ)+σ*A*(Real.log (h:ℝ)/(h:ℝ))) := by
      field_simp [hp0.ne']
      <;> ring
    rw [right] at hL'
    change Real.log M/(h:ℝ)+σ*A*(Real.log (h:ℝ)/(h:ℝ))<ε at hsmall
    have eR : t-ε≤ -(Real.log (prattCriticalSeedMass A h))/(h:ℝ) := by
      rw [neg_div]
      linarith
    exact_mod_cast eR
  apply le_of_forall_lt_imp_le_of_dense
  intro z hz
  cases z using EReal.rec with
  | bot => exact bot_le
  | top => exact (not_lt_of_ge le_top hz).elim
  | coe r =>
    have ht' : r<t := by exact_mod_cast hz
    simpa only [show t-(t-r)=r by ring] using hstep (t-r) (sub_pos.mpr ht')

#print axioms pratt_critical_lambda_ge_moment
end
end Pratt
