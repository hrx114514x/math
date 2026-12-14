import Suite.PrattResumeIteratesOriginalRealCarmichaelTypical

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

/-- The original joint real-scale Theorem profile: one common
exceptional set controls all positive Euler times and the entire
original range of Carmichael times, in either actual sample. -/
theorem pratt_iterates_original_real_joint_profile_typical
    (primeOnly : Bool) (ε : ℝ) (he : 0<ε)
    (hSeries : PrattEarlySourceSeries) (hInput : primeOnly=true→PrattEarlyResidueDyadInput)
    (hEarly : PrattEarlyStripeInputs primeOnly) (hLate : PrattLateStripeInputs primeOnly)
    (hNear : PrattNearOneStripeInputs primeOnly) :
    Tendsto (fun x : ℝ=>((prattRealEulerProfileErrors primeOnly x ε ∪
      prattRealCarmichaelProfileErrors primeOnly x ε).card:ℝ)/
      ((prattActualRealInputDyad primeOnly x).card:ℝ)) atTop (𝓝 0) := by
  let A (x : ℝ) := prattRealEulerProfileErrors primeOnly x ε
  let B (x : ℝ) := prattRealCarmichaelProfileErrors primeOnly x ε
  let P (x : ℝ) := prattActualRealInputDyad primeOnly x
  have hA := pratt_iterates_original_real_euler_typical primeOnly ε he hSeries hInput hEarly hLate
  have hB := pratt_iterates_original_real_carmichael_typical primeOnly ε he hSeries hInput hEarly hLate hNear
  have hAB := hA.add hB
  rw [add_zero] at hAB
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hAB
    (Eventually.of_forall (fun _=>by positivity))
  filter_upwards with x
  change ((A x∪B x).card:ℝ)/((P x).card:ℝ)≤
    ((A x).card:ℝ)/((P x).card:ℝ)+((B x).card:ℝ)/((P x).card:ℝ)
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le (A x) (B x)) (by positivity)

#print axioms pratt_iterates_original_real_joint_profile_typical
end
end Pratt
