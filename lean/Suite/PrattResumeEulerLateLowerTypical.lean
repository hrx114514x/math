import Suite.PrattResumeEulerLateStripeSeed
import Suite.PrattResumeEulerLateUpperIntegerDyad

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 5000000

def prattEulerLateLcmErrors (primeOnly : Bool) (M : ℕ) (ε : ℝ) : Finset ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  (prattLateInputDyad primeOnly M).filter (fun n=>∃ k : ℕ, T<(k:ℝ) ∧
      Real.log (prattLcmReach (phiAt n k):ℝ)<T*(prattLateEulerProfile T k-ε))

/-- Exact dyad-specific probability transfer from source m=1 seed
slice: simultaneous success of the actual stripes leads to the full
late lower envelope. This does not claim the analytic stripe-success
input itself. -/
theorem pratt_euler_late_lower_typical_from_stripes (primeOnly : Bool)
    (ε : ℝ) (hε : 0<ε)
    (hSeed : Tendsto (fun M : ℕ=>
      (((prattLateInputDyad primeOnly M).filter (fun n=>
        ¬PrattEulerLateStripeSeed n (2*M) (Real.log (Real.log (M:ℝ))) ε)).card:ℝ)/
        ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ=>((prattEulerLateLcmErrors primeOnly M ε).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨T₀,H⟩ := pratt_euler_late_full_from_literal_stripes ε hε
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hNat)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSeed
    (Eventually.of_forall (fun M=>by positivity))
  filter_upwards [hT.eventually_ge_atTop T₀] with M hM
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hD,k,hk,hBad⟩ := Finset.mem_filter.mp hn
  apply Finset.mem_filter.mpr
  refine ⟨hD,?_⟩
  intro hS
  have hnM := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hD).1).1
  have hN : 0<n := (Nat.zero_le _).trans_lt hnM
  exact (not_lt_of_ge (H (Real.log (Real.log (M:ℝ))) hM n (2*M) hN hS k hk).2) hBad

#print axioms pratt_euler_late_lower_typical_from_stripes
end
end Pratt
