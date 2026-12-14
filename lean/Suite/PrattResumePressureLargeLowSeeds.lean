import Suite.PrattResumePressureFiniteCutLedger
import Mathlib.Order.LiminfLimsup

namespace Pratt
open scoped BigOperators
open Filter
noncomputable section

theorem prattCriticalSeedMass_eventual_exp_bound (A t : ℝ)
    (h : (t:EReal)<prattCriticalLambda A) :
    ∀ᶠ j : ℕ in atTop, prattCriticalSeedMass A j≤Real.exp (-(t*j)) := by
  have H := eventually_lt_of_lt_liminf h (by isBoundedDefault)
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with j hj hj1
  by_cases z : prattCriticalSeedMass A j=0
  · rw [z]
    exact (Real.exp_pos _).le
  rw [prattCriticalRate,if_neg z] at hj
  have E : t< -(Real.log (prattCriticalSeedMass A j))/(j:ℝ) :=
    EReal.coe_lt_coe_iff.mp hj
  have hj0 : 0<(j:ℝ) := by exact_mod_cast (show 0<j from hj1)
  have EL := (lt_div_iff₀ hj0).mp E
  have M0 : 0≤prattCriticalSeedMass A j := by
    unfold prattCriticalSeedMass
    exact Finset.sum_nonneg (fun _ _=>by positivity)
  have ML : Real.log (prattCriticalSeedMass A j) < -(t*(j:ℝ)) := by linarith
  have M := Real.exp_lt_exp.mpr ML
  rw [Real.exp_log (M0.lt_of_ne (fun H=>z H.symm))] at M
  exact M.le

/-- Real separation of the two cutoffs used with late enough lower
vertices. The inputs are actual h,j, with a₀<A and j≥ξh. -/
theorem prattCutoff_narrow_below_seed_cutoff (a A ξ : ℝ)
    (ha : 0<A) (hAA : a<A) (hξ : 0<ξ) :
    ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, ξ*(h:ℝ)≤j →
      prattCriticalSeedCutoff a h≤prattCriticalSeedCutoff A j := by
  have T := (tendsto_rpow_atTop (sub_pos.mpr hAA)).comp tendsto_natCast_atTop_atTop
  have H := T.eventually_ge_atTop ((ξ^A)⁻¹)
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with h hh hp
  intro j hj
  have hp0 : 0<(h:ℝ) := by exact_mod_cast (show 0<h from hp)
  have A0 : 0<(h:ℝ)^a := Real.rpow_pos_of_pos hp0 _
  have C0 : 0<ξ^A := Real.rpow_pos_of_pos hξ _
  change (ξ^A)⁻¹≤(h:ℝ)^(A-a) at hh
  rw [Real.rpow_sub hp0] at hh
  have HM := (le_div_iff₀ A0).mp hh
  have H2 := mul_le_mul_of_nonneg_left HM C0.le
  rw [←mul_assoc,mul_inv_cancel₀ C0.ne',one_mul] at H2
  have HI : (h:ℝ)^a≤(j:ℝ)^A := by
    calc
      _≤ξ^A*(h:ℝ)^A := H2
      _=(ξ*(h:ℝ))^A := (Real.mul_rpow hξ.le hp0.le).symm
      _≤_ := Real.rpow_le_rpow (mul_nonneg hξ.le hp0.le) hj ha.le
  exact Nat.floor_mono (Real.exp_le_exp.mpr HI)

def prattEarlySeedReciprocal (Y j : ℕ) : ℝ :=
  ∑ r∈prattCriticalEarlySeeds Y j,1/(r:ℝ)

theorem prattEarlySeedReciprocal_le_seedMass (Y j : ℕ) (A : ℝ)
    (H : Y≤prattCriticalSeedCutoff A j) :
    prattEarlySeedReciprocal Y j≤prattCriticalSeedMass A j := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _=>by positivity)
  intro r hr
  obtain ⟨hI,hp,hh⟩:=Finset.mem_filter.mp hr
  obtain ⟨hr2,hrY⟩:=Finset.mem_Icc.mp hI
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨hr2,hrY.trans ((Nat.sub_le _ _).trans H)⟩, hp, hh⟩

/-- Exact large-j neutral seed estimate from the source, requiring
neither the block-tail sieve nor the progression hypothesis. -/
theorem pratt_critical_large_low_seed_mass (a A ξ t : ℝ) (ha : 0<A)
    (hAA : a<A) (hξ : 0<ξ) (ht : (t:EReal)<prattCriticalLambda A) :
    ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, ξ*(h:ℝ)≤j →
      prattEarlySeedReciprocal (prattCriticalSeedCutoff a h) j ≤ Real.exp (-(t*j)) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (prattCriticalSeedMass_eventual_exp_bound A t ht)
  filter_upwards [prattCutoff_narrow_below_seed_cutoff a A ξ ha hAA hξ,
    eventually_ge_atTop ⌈(J:ℝ)/ξ⌉₊] with h hcut hJcut
  intro j hj
  have H : (J:ℝ)/ξ≤(h:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hJcut)
  have JJ : (J:ℝ)≤j := (by simpa [mul_comm] using (div_le_iff₀ hξ).mp H : (J:ℝ)≤ξ*(h:ℝ)).trans hj
  have Jj : J≤j := by exact_mod_cast JJ
  exact (prattEarlySeedReciprocal_le_seedMass _ _ A (hcut j hj)).trans (hJ j Jj)

#print axioms pratt_critical_large_low_seed_mass
end
end Pratt
