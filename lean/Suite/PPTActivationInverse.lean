import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic

namespace PPTActivationInverse

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]

/-- An explicit Neumann solution together with the distance required for the
positive inverse construction. No positivity assumptions on the operator. -/
theorem near_inverse (T : V →L[𝕜] V) (b : V)
    (h : ‖1 - T‖ < 1/2) (hb : ‖b‖ ≤ 1) :
    ∃ w, T w = b ∧ ‖w-b‖ < 1 := by
  let U : V →L[𝕜] V := 1 - T
  have hu : ‖U‖ < 1 := by dsimp [U]; linarith
  obtain ⟨I, hI⟩ := isUnit_one_sub_of_norm_lt_one hu
  have hT : 1-U = T := by dsimp [U]; abel
  refine ⟨(↑I⁻¹ : V →L[𝕜] V) b, ?_, ?_⟩
  · rw [← hT, ← hI, ← ContinuousLinearMap.mul_apply]
    simp
  have hx : (↑I⁻¹ : V →L[𝕜] V) - 1 = ∑' i : ℕ, U^(i+1) := by
    have hi : Ring.inverse (1-U) = (↑I⁻¹ : V →L[𝕜] V) := by
      rw [← hI, Ring.inverse_unit]
    rw [← hi, ← geom_series_eq_inverse U hu, geom_series_succ U hu]
  have hs : Summable (fun i : ℕ => ‖U‖^(i+1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg _) hu)
  have hnum : (∑' i : ℕ, ‖U‖^(i+1)) = ‖U‖ / (1-‖U‖) := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (norm_nonneg _) hu]
    field_simp
  have hnorm : ‖(↑I⁻¹ : V →L[𝕜] V) - 1‖ < 1 := by
    rw [hx]
    have hle := tsum_of_norm_bounded hs.hasSum (fun i : ℕ => norm_pow_le' U (Nat.succ_pos i))
    rw [hnum] at hle
    apply hle.trans_lt
    apply (div_lt_iff₀ (sub_pos.mpr hu)).2
    simp only [one_mul]
    dsimp [U]
    linarith
  have he : ((↑I⁻¹ : V →L[𝕜] V) - 1) b = (↑I⁻¹ : V →L[𝕜] V) b - b := by simp
  rw [← he]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans_lt hnorm
  simpa using mul_le_mul_of_nonneg_left hb (norm_nonneg ((↑I⁻¹ : V →L[𝕜] V) - 1))

#print axioms near_inverse
end PPTActivationInverse
