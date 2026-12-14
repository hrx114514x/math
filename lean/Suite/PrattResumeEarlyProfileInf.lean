import Suite.PrattResumeEarlyRewardNet

namespace Pratt
noncomputable section

/-- Exact variational identity for the open reward interval, including
the endpoint optima not attained in that interval. -/
theorem pratt_early_profile_is_inf (c : ℝ) (hc : c∈Set.Icc (0:ℝ) 1) :
    sInf (Set.range (fun z : Set.Ioo (0:ℝ) 1=>prattEarlyTrial c z.val)) =
      prattEarlyEulerProfile c := by
  let S := Set.range (fun z : Set.Ioo (0:ℝ) 1=>prattEarlyTrial c z.val)
  have hB : prattEarlyEulerProfile c ∈ lowerBounds S := by
    rintro _ ⟨z,rfl⟩
    exact pratt_early_trial_lower hc.1 z.property.1
  have hNE : S.Nonempty := by
    refine ⟨prattEarlyTrial c (1/2),?_⟩
    exact ⟨⟨1/2,by constructor <;> norm_num⟩,rfl⟩
  apply le_antisymm _ (le_csInf hNE hB)
  by_contra! h
  have he : 0<sInf S-prattEarlyEulerProfile c := sub_pos.mpr h
  obtain ⟨z,hz,hG⟩ := pratt_early_trial_approx hc he
  have hh : sInf S≤prattEarlyTrial c z := csInf_le ⟨_,hB⟩ ⟨⟨z,hz⟩,rfl⟩
  linarith

#print axioms pratt_early_profile_is_inf
end
end Pratt
