import Suite.PrattResumeEarlyThreshold
import Mathlib.Topology.Compactness.Compact

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

def prattEarlyActiveProfiles (ε : ℝ) : Set ℝ :=
  Set.Icc (0:ℝ) 1 ∩ {m | ε≤prattEarlyEulerProfile m}

theorem pratt_early_active_profiles_compact (ε : ℝ) :
    IsCompact (prattEarlyActiveProfiles ε) :=
  isCompact_Icc.inter_right (isClosed_le continuous_const pratt_early_profile_continuous)

/-- The source compactness step: use the same finitely many local
depth windows on the entire active portion of the early curve.
The genuine slack for the floor operation is retained. -/
theorem pratt_early_seed_window_finite_cover (ε : ℝ) (he : 0<ε)
    (C : prattEarlyActiveProfiles ε→Set ℝ→Prop)
    (hW : ∀ m : prattEarlyActiveProfiles ε, ∃ U : Set ℝ,IsOpen U ∧ m.1∈U ∧ C m U) :
    ∃ I : Finset (prattEarlyActiveProfiles ε),
      ∃ U : prattEarlyActiveProfiles ε→Set ℝ,
      (∀ m∈I,IsOpen (U m) ∧ m.1∈U m ∧ C m (U m)) ∧
      ∀ c : prattEarlyActiveProfiles ε,
        ∃ m∈I,c.1∈U m ∧ prattEarlyEulerProfile c.1-ε≤prattEarlyEulerProfile m.1-ε/2-ε/4 := by
  classical
  choose U UO Um UC using hW
  let W (m : prattEarlyActiveProfiles ε) : Set ℝ :=
    U m ∩ prattEarlyEulerProfile ⁻¹'
      Set.Ioo (prattEarlyEulerProfile m.1-ε/4) (prattEarlyEulerProfile m.1+ε/4)
  have hOpen (m : prattEarlyActiveProfiles ε) : IsOpen (W m) :=
    (UO m).inter (isOpen_Ioo.preimage pratt_early_profile_continuous)
  have H : prattEarlyActiveProfiles ε⊆⋃ m,W m := by
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨⟨x,hx⟩,⟨Um ⟨x,hx⟩,?_⟩⟩
    exact ⟨by change prattEarlyEulerProfile x-ε/4<prattEarlyEulerProfile x; linarith,
      by change prattEarlyEulerProfile x<prattEarlyEulerProfile x+ε/4; linarith⟩
  obtain ⟨I,hI⟩ := (pratt_early_active_profiles_compact ε).elim_finite_subcover W hOpen H
  refine ⟨I,U,fun m _=>⟨UO m,Um m,UC m⟩,?_⟩
  intro c
  obtain ⟨m,hm,hc⟩ := Set.mem_iUnion₂.mp (hI c.2)
  have hc' : prattEarlyEulerProfile c.1<prattEarlyEulerProfile m.1+ε/4 := hc.2.2
  exact ⟨m,hm,hc.1,by linarith only [hc']⟩

/-- At large scale the active part never includes k=1, so the
source's exact k−1 prefix can be applied with k≥2. -/
theorem pratt_early_active_nonsingleton_eventually (ε : ℝ) (he : 0<ε) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 0<k →
      ε≤prattEarlyEulerProfile ((k:ℝ)/T) → 2≤k := by
  have h0 : prattEarlyEulerProfile (0:ℝ)=0 := by simp [pratt_early_profile_eq]
  have L := pratt_early_profile_continuous.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ=>t⁻¹) atTop (𝓝 0))
  have E : ∀ᶠ T : ℝ in atTop, prattEarlyEulerProfile (1/T)<ε := by
    have h : prattEarlyEulerProfile 0<ε := by rw [h0]; exact he
    simpa only [Function.comp_def,one_div] using L.eventually (eventually_lt_nhds h)
  filter_upwards [E] with T e
  intro k hk h
  by_cases H : k=1
  · subst k
    rw [Nat.cast_one] at h
    exact ((not_le_of_gt e) h).elim
  · omega

#print axioms pratt_early_seed_window_finite_cover
#print axioms pratt_early_active_nonsingleton_eventually
end
end Pratt
