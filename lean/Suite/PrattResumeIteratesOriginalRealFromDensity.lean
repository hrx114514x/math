import Suite.PrattResumeIteratesOriginalFixedFromDensity
import Suite.PrattResumeIteratesSeedLateTop
import Suite.PrattResumeIteratesOriginalRealJointTypical

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

def PrattOriginalAllCappedLocalDensity : Prop :=
  ∀ m δ : ℝ,0<m→m≤1→0≤δ→δ<prattEarlyEulerProfile m→
    ∃ η a b : ℝ,0<η ∧ η<1/6 ∧ 0<a ∧ a<m ∧ m<b ∧
      PrattIteratesCappedDyadDensity η δ 2 (fun z=>a<z ∧ z<b)

theorem pratt_iterates_seed_error_mono_cap (S : Finset ℕ) (X B K K' : ℕ)
    (H : ℕ→Prop) (leK : K≤K') :
    prattIteratesSeedFailure S X B K H⊆prattIteratesSeedFailure S X B K' H := by
  intro n h
  obtain ⟨hS,e,he,fail⟩:=Finset.mem_filter.mp h
  obtain ⟨d0,J0,Jd,r0,k0,kK,D⟩ := (pratt_iterates_seed_choices_mem B K H e).mp he
  exact Finset.mem_filter.mpr ⟨hS,e,(pratt_iterates_seed_choices_mem B K' H e).mpr
    ⟨d0,J0,Jd,r0,k0,kK.trans leK,D⟩,fail⟩

theorem pratt_iterates_original_early_from_capped_local
    (primeOnly : Bool) (hBV : PrattIteratesDyadicBV)
    (hLoc : PrattOriginalAllCappedLocalDensity) : PrattEarlyStripeInputs primeOnly := by
  intro ε he m
  have m0 : 0<m.1 := by
    have mn : 0≤m.1 := m.2.1.1
    have raw : ε≤prattEarlyEulerProfile m.1 := m.2.2
    by_contra! H
    have eq : m.1=0 := le_antisymm H mn
    rw [eq,prattEarlyEulerProfile,if_pos rfl] at raw
    exact not_le_of_gt he raw
  let δ := prattEarlyEulerProfile m.1-ε/2
  have hmA : ε≤prattEarlyEulerProfile m.1 := m.2.2
  have d0 : 0≤δ := by dsimp [δ]; linarith only [he,hmA]
  obtain ⟨η,a,b,η0,η1,a0,am,mb,D⟩ := hLoc m.1 δ m0 m.2.1.2
    d0 (by dsimp [δ]; linarith)
  refine ⟨Set.Ioo a b,isOpen_Ioo,⟨am,mb⟩,?_⟩
  have Tt := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop))
  have big := pratt_iterates_seed_from_capped_dyad_density primeOnly η δ 2 a η0 η1
    d0 (by norm_num) a0 (fun z=>a<z ∧ z<b)
    (fun _ h=>h.1) hBV D
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds big
    (Eventually.of_forall (fun _=>by positivity))
  filter_upwards [Tt.eventually_ge_atTop (0:ℝ)] with M T0
  let T := Real.log (Real.log (M:ℝ))
  change 0≤T at T0
  have K : ⌊T⌋₊≤⌊2*T⌋₊ := Nat.floor_mono (by linarith)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card
    (pratt_iterates_seed_error_mono_cap (prattLateInputDyad primeOnly M) (2*M)
      ⌊Real.exp (δ*T)⌋₊ ⌊T⌋₊ ⌊2*T⌋₊ (fun k=>a<(k:ℝ)/T ∧ (k:ℝ)/T<b) K)

/-- A single version of the manuscript's capped propagation
estimate supplies the early, extended near-one, and late seed
inputs simultaneously. The numerical-to-capped local analysis
and early upper-sieve series remain explicitly in scope. -/
theorem pratt_iterates_original_all_seed_inputs_from_local
    (primeOnly : Bool) (hBV : PrattIteratesDyadicBV)
    (hLoc : PrattOriginalAllCappedLocalDensity) :
    PrattEarlyStripeInputs primeOnly ∧ PrattNearOneStripeInputs primeOnly ∧
      PrattLateStripeInputs primeOnly := by
  have p1 : prattEarlyEulerProfile 1=1 := by simp [pratt_early_profile_eq]
  refine ⟨pratt_iterates_original_early_from_capped_local primeOnly hBV hLoc,?_,?_⟩
  · intro d d0 d1
    obtain ⟨η,a,b,η0,η1,a0,a1,b1,H⟩ := hLoc 1 (1-d/2) (by norm_num) le_rfl
      (by linarith) (by rw [p1]; linarith)
    exact pratt_iterates_near_one_actual_seed_from_density primeOnly d η a b d1 η0 η1 a0 a1 b1 hBV H
  · exact pratt_euler_peak_stripes_typical_from_capped_density primeOnly hBV
      (fun σ hσ hσ1=>hLoc 1 (1-σ/4) (by norm_num) le_rfl
        (by linarith) (by rw [p1]; linarith))

theorem pratt_iterates_original_real_joint_from_source_capped_density
    (primeOnly : Bool) (ε : ℝ) (he : 0<ε)
    (hSeries : PrattEarlySourceSeries) (hInput : primeOnly=true→PrattEarlyResidueDyadInput)
    (hBV : PrattIteratesDyadicBV) (hLoc : PrattOriginalAllCappedLocalDensity) :
    Tendsto (fun x : ℝ=>((prattRealEulerProfileErrors primeOnly x ε ∪
      prattRealCarmichaelProfileErrors primeOnly x ε).card:ℝ)/
      ((prattActualRealInputDyad primeOnly x).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨E,N,L⟩:=pratt_iterates_original_all_seed_inputs_from_local primeOnly hBV hLoc
  exact pratt_iterates_original_real_joint_profile_typical primeOnly ε he hSeries hInput E L N

#print axioms pratt_iterates_original_all_seed_inputs_from_local
#print axioms pratt_iterates_original_real_joint_from_source_capped_density
end
end Pratt
