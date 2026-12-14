import Suite.PrattResumeEulerLateUpperIntegerTypical
import Suite.PrattResumeEulerLateUpperPrimeTypical
import Suite.PrattResumeEulerLateLowerTypical

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 5000000

def prattEulerLateOmegaErrors (primeOnly : Bool) (M : ℕ) (ε : ℝ) : Finset ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  (prattLateInputDyad primeOnly M).filter (fun n=>∃ k : ℕ, T<(k:ℝ) ∧
      T*(prattLateEulerProfile T k+ε)<Real.log (1+((phiAt n k).primeFactors.card:ℝ)))

/-- The companion-sieve upper bound in both original dyad models,
with the explicit additive logarithmic error reduced to εT. -/
theorem pratt_euler_late_omega_typical (primeOnly : Bool) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun M : ℕ=>((prattEulerLateOmegaErrors primeOnly M ε).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) := by
  have hUpper : ∃ K : ℝ,Tendsto (fun M : ℕ=>((prattEulerLateDyadUpperErrors primeOnly M K).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) := by
    cases primeOnly
    · exact pratt_euler_late_upper_integer_dyad_typical
    · exact pratt_euler_late_upper_prime_dyad_typical
  obtain ⟨K,H⟩ := hUpper
  let T₀ := max 1 (max ((12/ε)^2) (2*K/ε))
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hNat)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall (fun M=>by positivity))
  filter_upwards [hT.eventually_ge_atTop T₀] with M hM
  let T := Real.log (Real.log (M:ℝ))
  change T₀≤T at hM
  have hT1 : 1≤T := (le_max_left _ _).trans hM
  have hT0 : 0<T := by linarith
  have hs : 12/ε≤Real.sqrt T := (Real.le_sqrt (by positivity) hT0.le).mpr
    ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
  have hSq := Real.sq_sqrt hT0.le
  have hs0 : 0<Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hSlim : 6*Real.sqrt T≤(ε/2)*T := by
    have HH := (div_le_iff₀ hε).mp hs
    have HH' := mul_le_mul_of_nonneg_right HH hs0.le
    nlinarith only [HH',congrArg (fun x : ℝ=>ε*x) hSq]
  have hLog : Real.log T≤2*Real.sqrt T := by
    have Hlog := Real.log_le_sub_one_of_pos hs0
    have Heq : Real.log T=2*Real.log (Real.sqrt T) := by
      nth_rw 1 [←hSq]
      rw [Real.log_pow]
      norm_num
    linarith only [Heq,Hlog]
  have hK : K≤(ε/2)*T := by
    have h := ((le_max_right ((12/ε)^2) (2*K/ε)).trans ((le_max_right _ _).trans hM))
    have h' := (div_le_iff₀ hε).mp h
    linarith only [h']
  have hTotal : 3*Real.log T+K≤ε*T := by linarith only [hLog,hSlim,hK]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hS,k,hk,hBad⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨hS,k,hk,?_⟩
  apply lt_of_le_of_lt _ hBad
  rw [mul_add]
  linarith only [hTotal]

/-- Input to the already verified three-profile conversion: actual
lower lcm and upper omega are simultaneous throughout k>T in the
source dyads. The sole analytic assumption is the original m=1 stripe
success event, explicitly represented by its bad-sample fraction. -/
theorem pratt_euler_late_two_envelopes_typical (primeOnly : Bool) (ε : ℝ) (hε : 0<ε)
    (hSeed : Tendsto (fun M : ℕ=>
      (((prattLateInputDyad primeOnly M).filter (fun n=>
        ¬PrattEulerLateStripeSeed n (2*M) (Real.log (Real.log (M:ℝ))) ε)).card:ℝ)/
        ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ=>(((prattEulerLateLcmErrors primeOnly M ε) ∪
      (prattEulerLateOmegaErrors primeOnly M ε)).card:ℝ) /
        ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) := by
  have HL := pratt_euler_late_lower_typical_from_stripes primeOnly ε hε hSeed
  have HU := pratt_euler_late_omega_typical primeOnly ε hε
  have H := HL.add HU
  rw [zero_add] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall (fun M=>by positivity))
  apply Eventually.of_forall
  intro M
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_union_le _ _)

#print axioms pratt_euler_late_two_envelopes_typical
end
end Pratt
