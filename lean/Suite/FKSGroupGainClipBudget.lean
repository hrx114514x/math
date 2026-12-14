import Suite.FKSGroupGainClipEnergy

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def gainBlockerExcess (ed : E→Finset V) (H : Finset E) (z : E→ℝ) : ℝ :=
  ∑ e∈H,z e*max (gainBlockerLoad ed H z e-1) 0

/-- The second inequality in (D), up to the actual beyond-first
blocker-count statistic bounded by the non-isolated graph links. -/
theorem gain_clip_D_bound_from_blocker_excess (ed : E→Finset V) (H : Finset E) (z w : E→ℝ)
    (ω : ℝ) (hω : 0≤ω) (hz : ∀ e∈H,0≤z e)
    (hr : ∀ e∈H,1≤(ed e).card)
    (hd : ∀ e∈H,z e-w e≤ω*(z e/((ed e).card:ℝ)^3)) :
    gainClipD ed H z w≤ω*(2*gainHighMoment ed H z+gainBlockerExcess ed H z) := by
  classical
  unfold gainClipD gainHighMoment gainBlockerExcess
  rw [mul_add,← mul_assoc,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  let a := z e/((ed e).card:ℝ)^3
  let b := gainBlockerLoad ed H z e
  let c := max (b-1) 0
  have ha₀ : 0≤a := by
    have HK : (0:ℝ)<(ed e).card := by exact_mod_cast hr e he
    exact div_nonneg (hz e he) (pow_nonneg HK.le _)
  have ha : a≤z e := by
    have HK : (1:ℝ)≤(ed e).card := by exact_mod_cast hr e he
    have HB : 1≤((ed e).card:ℝ)^3 := one_le_pow₀ HK
    exact (div_le_iff₀ (lt_of_lt_of_le one_pos HB)).mpr
      (by simpa using mul_le_mul_of_nonneg_left HB (hz e he))
  have hb₀ : 0≤b := gainBlockerLoad_nonneg ed H z hz e
  have hc₀ : 0≤c := le_max_right _ _
  have hb : 1+b≤2+c := by
    have HS : b-1≤c := le_max_left _ _
    linarith only [HS]
  have HS := mul_le_mul_of_nonneg_right (hd e he) (by linarith only [hb₀] : 0≤1+b)
  have HT := mul_le_mul_of_nonneg_left hb (mul_nonneg hω ha₀)
  have HU := mul_le_mul_of_nonneg_right ha hc₀
  change (z e-w e)*(1+b)≤(ω*2)*a+ω*(z e*c)
  calc
    _ ≤ ω*a*(1+b) := HS
    _ ≤ ω*a*(2+c) := HT
    _ ≤ ω*(2*a+z e*c) := by
      rw [show ω*a*(2+c)=ω*(2*a+a*c) by ring]
      exact mul_le_mul_of_nonneg_left (add_le_add_left HU _) hω
    _ = _ := by ring

theorem gain_clip_D_bound (ed : E→Finset V) (H : Finset E) (z y : E→ℝ)
    (ω M : ℝ) (hω : 0≤ω) (hz : ∀ e∈H,0≤z e) (hy : ∀ e∈H,0≤y e)
    (hr : ∀ e∈H,1≤(ed e).card)
    (hTarget : ∀ e∈H,z e≤(1+ω/((ed e).card:ℝ)^3)*y e)
    (hM : gainBlockerExcess ed H z≤M) :
    gainClipD ed H z (fun e => min (y e) (z e))≤ω*(2*gainHighMoment ed H z+M) := by
  have hd' (e : E) (he : e∈H) : z e-min (y e) (z e)≤ω*(z e/((ed e).card:ℝ)^3) := by
    have hr' : (0:ℝ)<(ed e).card := by exact_mod_cast hr e he
    exact (gain_clip_delta_of_target (z e) (y e) ω (ed e).card (hy e he) hω hr' (hz e he) (hTarget e he)).2
  exact (gain_clip_D_bound_from_blocker_excess ed H z _ ω hω hz hr hd').trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hM _) hω)

#print axioms gain_clip_D_bound
end
end FKS
