import Suite.PrattResumeIteratesSeedEarlyFloor
import Suite.PrattResumeIteratesSeedChoiceSuccess

namespace Pratt
open Set Filter
open scoped Topology BigOperators Classical
noncomputable section

def prattEarlyJointLcmErrors (primeOnly : Bool) (M : ℕ) (ε : ℝ) : Finset ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  (prattLateInputDyad primeOnly M).filter (fun n=>∃ k : ℕ,
    0<k ∧ (k:ℝ)≤T ∧
    let a := prattEarlyEulerProfile ((k:ℝ)/T)
    Real.log (prattLcmReach (phiAt n k):ℝ)<(a-ε)*T ∨
    Real.log (prattLcmReach ((groupCarmichael^[k]) n):ℝ)<(a-ε)*T)

def prattEarlyLocalSeedErrors (primeOnly : Bool) (M : ℕ) (δ : ℝ) (U : Set ℝ) : Finset ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  prattIteratesSeedFailure (prattLateInputDyad primeOnly M) (2*M) ⌊Real.exp (δ*T)⌋₊ ⌊T⌋₊
    (fun k=>(k:ℝ)/T∈U)

/-- Original early J=1 lcm envelope in both sampled models, derived
from only the local stripe windows of the source. A finite union of
genuine bad sample sets controls both φ and λ at all early times. -/
theorem pratt_iterates_early_joint_lcm_from_local_seeds (primeOnly : Bool) (ε : ℝ) (he : 0<ε)
    (hLocal : ∀ m : prattEarlyActiveProfiles ε, ∃ U : Set ℝ,IsOpen U ∧ m.1∈U ∧
      Tendsto (fun M : ℕ=>
        ((prattEarlyLocalSeedErrors primeOnly M (prattEarlyEulerProfile m.1-ε/2) U).card:ℝ)/
          ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ=>((prattEarlyJointLcmErrors primeOnly M ε).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) := by
  classical
  let C (m : prattEarlyActiveProfiles ε) (U : Set ℝ) : Prop :=
    Tendsto (fun M : ℕ=>
      ((prattEarlyLocalSeedErrors primeOnly M (prattEarlyEulerProfile m.1-ε/2) U).card:ℝ)/
        ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0)
  obtain ⟨I,U,hI,hCover⟩ := pratt_early_seed_window_finite_cover ε he C hLocal
  let Seeds (M : ℕ) (m : prattEarlyActiveProfiles ε) : Finset ℕ :=
    prattEarlyLocalSeedErrors primeOnly M (prattEarlyEulerProfile m.1-ε/2) (U m)
  let N (M : ℕ) : ℝ := ((prattLateInputDyad primeOnly M).card:ℝ)
  have hSum : Tendsto (fun M : ℕ=>∑ m∈I,((Seeds M m).card:ℝ)/N M) atTop (𝓝 0) := by
    have H : Tendsto (fun M : ℕ=>∑ m∈I,((Seeds M m).card:ℝ)/N M) atTop
        (𝓝 (∑ _m∈I,(0:ℝ))) :=
      tendsto_finset_sum I (fun m hm=>(hI m hm).2.2)
    simpa only [Finset.sum_const_zero] using H
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hNat)
  have he4 : 0<ε/4 := by positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
    (Eventually.of_forall (fun _=>by positivity))
  filter_upwards [hT.eventually_gt_atTop (0:ℝ),
    hT.eventually_ge_atTop (Real.log 2/(ε/4)),hT.eventually (pratt_early_active_nonsingleton_eventually ε he)]
    with M hT0 sGrow hK2
  let T := Real.log (Real.log (M:ℝ))
  change 0<T at hT0
  have hGrow : (2:ℝ)≤Real.exp ((ε/4)*T) := by
    have J := (div_le_iff₀ he4).mp sGrow
    rw [←Real.exp_log (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    change Real.log 2≤T*(ε/4) at J
    simpa only [mul_comm T] using J
  have hSub : prattEarlyJointLcmErrors primeOnly M ε⊆I.biUnion (Seeds M) := by
    intro n hn
    obtain ⟨hD,k,hk,hkT,hBad⟩:=Finset.mem_filter.mp hn
    have hn0 : 0<n :=
      (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hD).1).1
    let x := (k:ℝ)/T
    let a := prattEarlyEulerProfile x
    by_cases ha : ε≤a
    · have k2 := hK2 k hk ha
      have kF : k≤⌊T⌋₊ := (Nat.le_floor_iff hT0.le).mpr hkT
      have xM : x∈prattEarlyActiveProfiles ε :=
        ⟨⟨div_nonneg (Nat.cast_nonneg _) hT0.le,(div_le_one hT0).mpr hkT⟩,ha⟩
      obtain ⟨m,hm,hU,slack⟩ := hCover ⟨x,xM⟩
      by_cases hMember : n∈I.biUnion (Seeds M)
      · exact hMember
      exfalso
      have good : n∉Seeds M m := fun hn=>hMember (Finset.mem_biUnion.mpr ⟨m,hm,hn⟩)
      let b := prattEarlyEulerProfile m.1-ε/2
      have D := pratt_seed_j_one_actual_lcm (prattLateInputDyad primeOnly M) (2*M)
        ⌊Real.exp (b*T)⌋₊ ⌊T⌋₊ n k (fun k=>((k:ℝ)/T)∈U m) hn0 hD k2 kF hU good
      have φ := pratt_early_log_lower_of_literal_lcm hT0 he ha slack hGrow (phiAt_pos hn0 k) D.1
      have C := pratt_early_log_lower_of_literal_lcm hT0 he ha slack hGrow
        (groupCarmichael_iterate_pos hn0 k) D.2
      exact hBad.elim (not_lt_of_ge φ) (not_lt_of_ge C)
    · exact (hBad.elim
        (not_lt_of_ge (pratt_early_trivial_log_lower hT0.le (le_of_not_ge ha) (phiAt_pos hn0 k)))
        (not_lt_of_ge (pratt_early_trivial_log_lower hT0.le (le_of_not_ge ha)
          (groupCarmichael_iterate_pos hn0 k)))).elim
  have hC : ((prattEarlyJointLcmErrors primeOnly M ε).card:ℝ)≤
      ∑ m∈I,((Seeds M m).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
  change ((prattEarlyJointLcmErrors primeOnly M ε).card:ℝ)/N M≤_
  rw [←Finset.sum_div]
  exact div_le_div_of_nonneg_right hC (by dsimp [N]; positivity)

#print axioms pratt_iterates_early_joint_lcm_from_local_seeds
end
end Pratt
