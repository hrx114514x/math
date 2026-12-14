import Suite.RankV10ExteriorRankOneDeterminant
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2400000

/-- In finite dimension a norm-one orthogonal cross-projection forces
an actual common unit vector. Compactness supplies attainment, so
no approximate maximizer is used in the exterior argument. -/
theorem norm_one_cross_projection_has_common_unit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L K : Submodule ℂ E) [Nontrivial L]
    (h : ‖K.orthogonalProjection.comp L.subtypeL‖ = 1) :
    ∃ x : L, ‖x‖ = 1 ∧ (x:E) ∈ K := by
  classical
  letI : ProperSpace L := FiniteDimensional.proper_rclike ℂ L
  let P := K.orthogonalProjection.comp L.subtypeL
  let f (a : L) : ℝ := ‖P a‖
  have hnorm (a : L) (ha : a ≠ 0) :
      ‖((‖a‖:ℝ):ℂ)⁻¹ • a‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg a),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  obtain ⟨a,ha⟩ := exists_ne (0:L)
  have hn : (Metric.sphere (0:L) 1).Nonempty := by
    refine ⟨((‖a‖:ℝ):ℂ)⁻¹ • a,?_⟩
    simpa only [Metric.mem_sphere,dist_zero_right] using hnorm a ha
  have hcont : Continuous f := P.continuous.norm
  obtain ⟨x,hx,hMax⟩ := (isCompact_sphere (0:L) 1).exists_isMaxOn hn hcont.continuousOn
  have hx1 : ‖x‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hx
  have hbound : ‖P‖ ≤ ‖P x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro b
    by_cases hb : b=0
    · simp [hb]
    · let y := ((‖b‖:ℝ):ℂ)⁻¹ • b
      have hy : y ∈ Metric.sphere (0:L) 1 := by
        simpa only [Metric.mem_sphere,dist_zero_right,y] using hnorm b hb
      have H : ‖P y‖ ≤ ‖P x‖ := hMax hy
      change ‖P (((‖b‖:ℝ):ℂ)⁻¹ • b)‖ ≤ _ at H
      rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg b)] at H
      exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hb)).mp H |>.trans_eq (mul_comm _ _)
  change ‖P‖=1 at h
  have hxP : ‖P x‖=1 := le_antisymm (by simpa [hx1,h] using P.le_opNorm x) (h ▸ hbound)
  have hpy := K.orthogonalProjectionFn_norm_sq (x:E)
  have he : ((P x : K) : E) = K.orthogonalProjectionFn (x:E) := rfl
  rw [← he] at hpy
  change ‖x‖*‖x‖ = ‖(x:E)-((P x : K) : E)‖*‖(x:E)-((P x : K) : E)‖+‖P x‖*‖P x‖ at hpy
  rw [hx1,hxP] at hpy
  have he' : ‖(x:E)-((P x : K) : E)‖=0 := by nlinarith [norm_nonneg ((x:E)-((P x : K) : E))]
  have hxe := sub_eq_zero.mp (norm_eq_zero.mp he')
  exact ⟨x,hx1,hxe ▸ (P x).2⟩

#print axioms norm_one_cross_projection_has_common_unit
end PPTRank
