import Suite.PrattResumeIteratesPeakLcm
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Compactness.Compact

namespace Pratt
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

def prattEarlyTrial (c z : ℝ) : ℝ := z-c*Real.log z

theorem pratt_early_profile_eq (c : ℝ) : prattEarlyEulerProfile c=c-c*Real.log c := by
  unfold prattEarlyEulerProfile
  split_ifs with h
  · rw [h,zero_mul,sub_zero]
  · ring

theorem pratt_early_profile_continuous : Continuous prattEarlyEulerProfile := by
  rw [show prattEarlyEulerProfile=(fun c : ℝ=>c-c*Real.log c) from funext pratt_early_profile_eq]
  exact continuous_id.sub Real.continuous_mul_log

theorem pratt_early_trial_lower {c z : ℝ} (hc : 0≤c) (hz : 0<z) :
    prattEarlyEulerProfile c≤prattEarlyTrial c z := by
  by_cases h : c=0
  · simp [h,prattEarlyTrial,prattEarlyEulerProfile,hz.le]
  have hc' : 0<c := lt_of_le_of_ne hc (Ne.symm h)
  have L := Real.log_le_sub_one_of_pos (div_pos hz hc')
  rw [Real.log_div hz.ne' hc'.ne'] at L
  have H := mul_le_mul_of_nonneg_left L hc
  have H' : c*(z/c-1)=z-c := by field_simp [hc'.ne']
  rw [H'] at H
  rw [pratt_early_profile_eq,prattEarlyTrial]
  nlinarith only [H]

theorem pratt_early_trial_approx {c ε : ℝ} (hc : c∈Set.Icc (0:ℝ) 1) (he : 0<ε) :
    ∃ z∈Set.Ioo (0:ℝ) 1, prattEarlyTrial c z<prattEarlyEulerProfile c+ε := by
  by_cases h0 : c=0
  · subst c
    let z := min (ε/2) (1/2)
    have hz : 0<z := lt_min (by linarith) (by norm_num)
    have hz1 : z<1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨z,⟨hz,hz1⟩,?_⟩
    simp only [prattEarlyTrial,pratt_early_profile_eq,zero_mul,sub_zero,zero_add]
    exact (min_le_left _ _).trans_lt (by linarith)
  by_cases h1 : c=1
  · subst c
    let a := ε/2
    have ha : 0<a := by unfold a; linarith
    let z := (1+a)⁻¹
    have hp : 0<1+a := by linarith
    have hz : 0<z := inv_pos.mpr hp
    have hz1 : z<1 := by
      change (1+a)⁻¹ < 1
      rw [inv_lt_one₀ hp]
      linarith
    refine ⟨z,⟨hz,hz1⟩,?_⟩
    have hLog := Real.log_le_sub_one_of_pos hp
    have H : prattEarlyTrial 1 z=z+Real.log (1+a) := by simp [prattEarlyTrial,z,Real.log_inv,sub_neg_eq_add]
    rw [H,pratt_early_profile_eq,Real.log_one,mul_zero,sub_zero]
    unfold a at hLog
    linarith
  · have hc0 : 0<c := lt_of_le_of_ne hc.1 (Ne.symm h0)
    have hc1 : c<1 := lt_of_le_of_ne hc.2 h1
    refine ⟨c,⟨hc0,hc1⟩,?_⟩
    rw [pratt_early_profile_eq,prattEarlyTrial]
    linarith

/-- Uniform finite interior reward net, including both endpoint losses. -/
theorem pratt_early_finite_reward_net (ε : ℝ) (he : 0<ε) :
    ∃ Z : Finset ℝ, (∀ z∈Z,0<z∧z<1) ∧
      ∀ c∈Set.Icc (0:ℝ) 1, ∃ z∈Z,
        prattEarlyEulerProfile c≤prattEarlyTrial c z ∧
        prattEarlyTrial c z<prattEarlyEulerProfile c+ε := by
  classical
  let I := Set.Ioo (0:ℝ) 1
  let U (z : I) := {c : ℝ | prattEarlyTrial c z.val<prattEarlyEulerProfile c+ε}
  have hU (z : I) : IsOpen (U z) :=
    isOpen_lt (continuous_const.sub (continuous_id.mul continuous_const))
      (pratt_early_profile_continuous.add continuous_const)
  have hCover : Set.Icc (0:ℝ) 1 ⊆ ⋃ z : I,U z := by
    intro c hc
    obtain ⟨z,hz,h⟩ := pratt_early_trial_approx hc he
    exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩,h⟩
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_finite_subcover U hU hCover
  let Z := T.map (⟨Subtype.val,Subtype.val_injective⟩ : I↪ℝ)
  refine ⟨Z,?_,?_⟩
  · intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hz
    exact x.property
  · intro c hc
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hT hc)
    obtain ⟨hzT,h⟩ := Set.mem_iUnion.mp hz
    exact ⟨z.val,Finset.mem_map.mpr ⟨z,hzT,rfl⟩,pratt_early_trial_lower hc.1 z.property.1,h⟩

#print axioms pratt_early_finite_reward_net
end
end Pratt
