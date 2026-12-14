import Suite.PrattResumePressureCriticalURho
import Suite.PrattResumePressureCriticalRankinAbsorb

namespace Pratt
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- The source's (o(1)) in the dyadic Rankin rate, uniformly in
the actual growing tuple dyad satisfying the indicated log scales. -/
theorem pratt_critical_dyadic_terminal_exp_from_U {ρ : ℝ} (U : PrattCriticalGrowingTupleURho ρ)
    (η δ ε b k : ℝ) (hη : 0<η) (hηρ : η<ρ)
    (hε : 0<ε) (hb : 0<b) (hk : 0<k) :
    ∃ Q₀ : ℕ, ∀ᶠ h : ℕ in atTop, ∀ Q≥Q₀, 2≤Q → ∀ j : ℕ, 1≤j →
      (j:ℝ)≤(1-η)*Real.log (Q:ℝ)/Real.log (Real.log (Q:ℝ)) →
      b*(h:ℝ)≤Real.log (Q:ℝ) →
      Real.log (Q:ℝ)≤(h:ℝ)^(1+δ) →
      k*(h:ℝ)/Real.log (h:ℝ)≤(j:ℝ) →
      (∑ p∈prattGrowingTerminals Q (prattCriticalGrowingWords Q j),1/(p:ℝ))≤
        Real.exp (-(ρ-η-δ-ε)*(j:ℝ)*Real.log (h:ℝ)) := by
  obtain ⟨Q₀,F⟩ := pratt_critical_actual_dyadic_terminal_mass_opt U η hη hηρ
  refine ⟨Q₀,?_⟩
  have Hlog : Tendsto (fun h : ℕ=>Real.log (h:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have Hrate : Tendsto (fun h : ℕ=>(2-Real.log k)/Real.log (h:ℝ)+
      Real.log (Real.log (h:ℝ))/Real.log (h:ℝ)) atTop (𝓝 0) := by
    have E : Tendsto (fun X : ℝ=>Real.log X/X) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa using (tendsto_const_nhds.div_atTop Hlog :
      Tendsto (fun h : ℕ=>(2-Real.log k)/Real.log (h:ℝ)) atTop (𝓝 0)).add (E.comp Hlog)
  filter_upwards [eventually_ge_atTop (2:ℕ),
    Hlog.eventually_ge_atTop ((-(ρ-η)*Real.log b)/(ε/2)),
    Hrate.eventually (gt_mem_nhds (show 0<ε/2 by positivity))] with h hh hC hR
  intro Q hQ0 hQ j hj hAd hLow hHigh hjLow
  let L := Real.log (h:ℝ)
  let u := Real.log (Q:ℝ)
  have hp : 0<(h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have Lp : 0<L := Real.log_pos (by exact_mod_cast (show 1<h by omega))
  have up : 0<u := Real.log_pos (by exact_mod_cast (show 1<Q by omega))
  have jpos : 0<j := by omega
  have LL : Real.log b+L≤Real.log u := by
    have T := Real.log_le_log (mul_pos hb hp) hLow
    rwa [Real.log_mul hb.ne' hp.ne'] at T
  have UU : Real.log u≤(1+δ)*L := by
    have T := Real.log_le_log up hHigh
    rwa [Real.log_rpow hp] at T
  have JJ : Real.log k+L-Real.log L≤Real.log (j:ℝ) := by
    have T := Real.log_le_log (div_pos (mul_pos hk hp) Lp) hjLow
    rwa [Real.log_div (mul_ne_zero hk.ne' hp.ne') Lp.ne',Real.log_mul hk.ne' hp.ne'] at T
  have E₁ : (ρ-η)*(L-Real.log u)≤ε*L/2 := by
    have E := mul_le_mul_of_nonneg_left (show L-Real.log u≤-Real.log b by linarith only [LL]) (sub_nonneg.mpr hηρ.le)
    have C := (div_le_iff₀ (show 0<ε/2 by positivity)).mp hC
    linarith only [E,C]
  have E₂ : 2+Real.log u-Real.log (j:ℝ)≤(δ+ε/2)*L := by
    change (2-Real.log k)/L+Real.log L/L<ε/2 at hR
    rw [←add_div] at hR
    have T := (div_lt_iff₀ Lp).mp hR
    linarith only [UU,JJ,T]
  exact (F Q hQ0 hQ j hj hAd).trans
    (pratt_rankin_power_to_exponential ρ η δ ε L u j hηρ.le up jpos E₁ E₂)

#print axioms pratt_critical_dyadic_terminal_exp_from_U
end
end Pratt
