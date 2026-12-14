import Suite.PrattResumeEarlyRewardNet
import Mathlib.Topology.Order.IntermediateValue

namespace Pratt
open scoped Topology
noncomputable section

theorem pratt_early_profile_strict_inside :
    StrictMonoOn prattEarlyEulerProfile (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hAux (b : ℝ) (hb0 : 0<b) (hb1 : b<1) (hxb : x<b) :
      prattEarlyEulerProfile x<prattEarlyEulerProfile b := by
    apply (pratt_early_trial_lower hx.1 hb0).trans_lt
    rw [prattEarlyTrial,pratt_early_profile_eq]
    have hL := Real.log_neg hb0 hb1
    nlinarith only [mul_pos (sub_pos.mpr hxb) (neg_pos.mpr hL)]
  by_cases hY : y<1
  · exact hAux y (hx.1.trans_lt hxy) hY hxy
  · have hy' : y=1 := le_antisymm hy.2 (le_of_not_gt hY)
    have hX : x<1 := hy' ▸ hxy
    let z := (x+1)/2
    have hZ : 0<z := by unfold z; linarith [hx.1]
    have hZ1 : z<1 := by unfold z; linarith
    have hXZ : x<z := by unfold z; linarith
    apply (hAux z hZ hZ1 hXZ).trans_le
    have H := pratt_early_trial_lower hZ.le (show (0:ℝ)<1 by norm_num)
    rw [hy',pratt_early_profile_eq (1:ℝ)]
    simpa [prattEarlyTrial] using H

/-- The threshold c_a in the original final corollary is genuinely
defined by a unique root in (0,1). -/
theorem pratt_early_threshold_unique (a : ℝ) (ha : 0<a) (ha' : a<1) :
    ∃! c : ℝ, c∈Set.Ioo (0:ℝ) 1 ∧ prattEarlyEulerProfile c=a := by
  have h₀ : prattEarlyEulerProfile 0=0 := by simp [pratt_early_profile_eq]
  have h₁ : prattEarlyEulerProfile 1=1 := by simp [pratt_early_profile_eq]
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1)
    pratt_early_profile_continuous.continuousOn
    (by simpa only [h₀,h₁] using (show a∈Set.Icc (0:ℝ) 1 from ⟨ha.le,ha'.le⟩))
  have hc0 : 0<c := by
    by_contra! h
    have H : c=0 := le_antisymm h hc.1
    rw [H,h₀] at he
    linarith
  have hc1 : c<1 := by
    by_contra! h
    have H : c=1 := le_antisymm hc.2 h
    rw [H,h₁] at he
    linarith
  refine ⟨c,⟨⟨hc0,hc1⟩,he⟩,?_⟩
  intro b hb
  exact pratt_early_profile_strict_inside.injOn ⟨hb.1.1.le,hb.1.2.le⟩ hc (hb.2.trans he.symm)

#print axioms pratt_early_threshold_unique
end
end Pratt
