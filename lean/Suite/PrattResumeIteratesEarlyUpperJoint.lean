import Suite.PrattResumeIteratesEarlyPrimeUpperExact

namespace Pratt
open Set Filter
open scoped Topology BigOperators Classical
noncomputable section

def prattEarlyJointOmegaErrors (primeOnly : Bool) (M : ℕ) (ε : ℝ) : Finset ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  (prattLateInputDyad primeOnly M).filter (fun n=>∃ k : ℕ,
    0<k ∧ (k:ℝ)≤T ∧
    let a := prattEarlyEulerProfile ((k:ℝ)/T)
    T*(a+ε)<Real.log (1+((phiAt n k).primeFactors.card:ℝ)) ∨
    T*(a+ε)<Real.log (1+(((groupCarmichael^[k]) n).primeFactors.card:ℝ)))

theorem pratt_early_integer_sample_card (M : ℕ) : (prattLateInputDyad false M).card=M := by
  simp [prattLateInputDyad,Nat.card_Ioc,two_mul]

theorem pratt_early_prime_sample_exact (M : ℕ) :
    prattLateInputDyad true M=prattEarlyDyadPrimeSample (2*M) := by
  simp [prattLateInputDyad,prattEarlyDyadPrimeSample,show 2*M/2=M by omega]

/-- Reindex the original integer version from j to n=j+1 and
the prime version directly. Thus both actual upper envelopes use
exactly the same probability spaces as the lcm lower. -/
theorem pratt_early_joint_omega_dyad_typical (primeOnly : Bool) (ε : ℝ) (he : 0<ε)
    (hSeries : PrattEarlySourceSeries) (hInput : primeOnly=true→PrattEarlyResidueDyadInput) :
    Tendsto (fun M : ℕ=>((prattEarlyJointOmegaErrors primeOnly M ε).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) := by
  classical
  cases primeOnly
  · have hUpper := pratt_early_integer_dyad_profile_conditional ε he hSeries
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall (fun _=>by positivity))
    filter_upwards with M
    rw [pratt_early_integer_sample_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    have sub : prattEarlyJointOmegaErrors false M ε⊆(prattEarlyDyadUpperErrors ε M).image (fun j=>j+1) := by
      intro n hn
      obtain ⟨hD,k,hk,hkT,hBad⟩:=Finset.mem_filter.mp hn
      have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hD).1
      have J : n-1+1=n := by omega
      refine Finset.mem_image.mpr ⟨n-1,?_ ,J⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,k,hkT,?_⟩
      simpa only [J,phiAt] using hBad
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  · have hUpper := pratt_early_prime_dyad_without_cardinality_input ε he hSeries (hInput rfl)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall (fun _=>by positivity))
    filter_upwards with M
    rw [pratt_early_prime_sample_exact]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hD,k,hk,hkT,hBad⟩:=Finset.mem_filter.mp hn
    apply Finset.mem_filter.mpr
    refine ⟨by rwa [←pratt_early_prime_sample_exact],k,hkT,?_⟩
    simpa only [phiAt] using hBad

#print axioms pratt_early_prime_sample_exact
#print axioms pratt_early_joint_omega_dyad_typical
end
end Pratt
