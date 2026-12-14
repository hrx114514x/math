import Suite.PrattResumeIteratesProfileScaleDrift

namespace Pratt
open Set Filter
open scoped Topology
noncomputable section

/-- Uniform stability of the literal early/late profile under a bounded
ambient scale shift. Includes the mixed case where k moves across the
junction at T; no unstated continuity of the piecewise expression. -/
theorem pratt_original_profile_uniform_bounded_scale_shift (ε D : ℝ)
    (he : 0<ε) (hD : 0≤D) :
    ∀ᶠ T : ℝ in atTop, ∀ V : ℝ, T≤V → V≤T+D →
      ∀ k : ℕ, |prattEulerTargetProfile V k-prattEulerTargetProfile T k|≤ε := by
  let K := Set.Icc (0:ℝ) 1
  have compactK : IsCompact K := isCompact_Icc
  have HU := compactK.uniformContinuousOn_of_continuous pratt_early_profile_continuous.continuousOn
  obtain ⟨δ,δ0,hδ⟩ := Metric.uniformContinuousOn_iff.mp HU (ε/2) (by positivity)
  let c := min δ (ε/4)
  have c0 : 0<c := lt_min δ0 (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (D/c+1)] with T hT hTD
  intro V hTV hV k
  have T0 : 0<T := by linarith
  have V0 := T0.trans_le hTV
  let d := (V-T)/T
  have dc : d<c := by
    apply (div_lt_iff₀ T0).mpr
    have hSmall : D/c<T := by linarith
    have F := (div_lt_iff₀ c0).mp hSmall
    nlinarith only [F,hV]
  have dδ : d<δ := dc.trans_le (min_le_left _ _)
  have dε : d<ε/4 := dc.trans_le (min_le_right _ _)
  by_cases hK : (k:ℝ)≤T
  · have hKV := hK.trans hTV
    rw [prattEulerTargetProfile,if_pos hKV,prattEulerTargetProfile,if_pos hK]
    have X : ((k:ℝ)/T)∈K := ⟨div_nonneg (Nat.cast_nonneg _) T0.le,(div_le_one T0).mpr hK⟩
    have Y : ((k:ℝ)/V)∈K := ⟨div_nonneg (Nat.cast_nonneg _) V0.le,(div_le_one V0).mpr hKV⟩
    have dR := pratt_ratio_time_drift T0 hTV (Nat.cast_nonneg k) hKV
    have U : dist ((k:ℝ)/V) ((k:ℝ)/T)<δ := by
      rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg dR.1]
      exact dR.2.trans_lt dδ
    have E := hδ ((k:ℝ)/V) Y ((k:ℝ)/T) X U
    rw [Real.dist_eq] at E
    linarith only [E,he]
  · by_cases hKV : (k:ℝ)≤V
    · have kk : T<(k:ℝ) := lt_of_not_ge hK
      rw [prattEulerTargetProfile,if_pos hKV,prattEulerTargetProfile,if_neg hK]
      have Y : ((k:ℝ)/V)∈K := ⟨div_nonneg (Nat.cast_nonneg _) V0.le,(div_le_one V0).mpr hKV⟩
      have O : (1:ℝ)∈K := ⟨by norm_num,le_rfl⟩
      have E : dist ((k:ℝ)/V) 1<δ := by
        rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr Y.2)]
        have H := (pratt_ratio_time_drift T0 hTV T0.le hTV).2
        rw [div_self T0.ne'] at H
        have I := div_le_div_of_nonneg_right kk.le V0.le
        exact (show 1-(k:ℝ)/V≤d by linarith only [H,I]).trans_lt dδ
      have HL := hδ ((k:ℝ)/V) Y 1 O E
      rw [Real.dist_eq,show prattEarlyEulerProfile 1=1 by simp [pratt_early_profile_eq]] at HL
      have ll0 : 0≤Real.log ((k:ℝ)/T) := Real.log_nonneg ((one_le_div T0).mpr kk.le)
      have y0 : 0<(k:ℝ)/T := div_pos (T0.trans kk) T0
      have AL : Real.log ((k:ℝ)/T)≤d := by
        have H := Real.log_le_sub_one_of_pos (div_pos V0 T0)
        have J := Real.log_le_log y0 (div_le_div_of_nonneg_right hKV T0.le)
        have E' : V/T-1=d := by dsimp [d]; field_simp [T0.ne'] <;> ring
        exact J.trans (H.trans_eq E')
      have AL' : Real.log ((k:ℝ)/T)/T≤d := by
        apply (div_le_iff₀ T0).mpr
        have d0 := div_nonneg (sub_nonneg.mpr hTV) T0.le
        have H := mul_nonneg d0 (sub_nonneg.mpr hT)
        nlinarith only [AL,H]
      have late1 : prattLateEulerProfile T k≤1 := by
        unfold prattLateEulerProfile
        exact max_le (by norm_num) (by linarith only [div_nonneg ll0 T0.le])
      have lateB : |1-prattLateEulerProfile T k|≤d := by
        rw [abs_of_nonneg (sub_nonneg.mpr late1)]
        have H : 1-Real.log ((k:ℝ)/T)/T≤prattLateEulerProfile T k := le_max_right _ _
        linarith only [H,AL']
      rw [show prattEarlyEulerProfile ((k:ℝ)/V)-prattLateEulerProfile T k =
          (prattEarlyEulerProfile ((k:ℝ)/V)-1)+(1-prattLateEulerProfile T k) by ring]
      exact (abs_add_le _ _).trans (by linarith only [HL,lateB,dε,he])
    · rw [prattEulerTargetProfile,if_neg hKV,prattEulerTargetProfile,if_neg hK]
      exact (pratt_late_profile_time_drift k hT hTV (lt_of_not_ge hKV)).trans
        (by linarith only [dε,he])

#print axioms pratt_original_profile_uniform_bounded_scale_shift
end
end Pratt
