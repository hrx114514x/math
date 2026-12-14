import Suite.PartiteArithmetic
import Mathlib.Analysis.InnerProductSpace.Basic

open scoped BigOperators InnerProductSpace
namespace LeanSuite.PartiteVectorMoment

/-- Core second-moment inequality, in raw (not normalized) group vectors.
The only geometric hypothesis is crossed inner products at least the
product of the corresponding masses. Zero-mass groups are allowed. -/
theorem transversal_vector_moment {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : ι → ℝ) (W : ι → E) (m : ℝ)
    (hz : ∀ i, 0 ≤ z i) (hm : ∀ i, z i ≤ m)
    (cross : ∀ i j, i ≠ j → z i * z j ≤ ⟪W i, W j⟫_ℝ) :
    (∑ i, z i)^2 ≤ ‖∑ i, W i‖^2 + (max (2*m-(∑ i, z i)) 0)^2 := by
  classical
  by_cases diag : ∀ i, (z i)^2 ≤ ‖W i‖^2
  · have hpair (i j : ι) : z i * z j ≤ ⟪W i, W j⟫_ℝ := by
      by_cases h : i = j
      · subst j
        rw [real_inner_self_eq_norm_sq, ← pow_two]
        exact diag i
      · exact cross i j h
    have hsum : (∑ i, ∑ j, z i * z j) ≤ ∑ i, ∑ j, ⟪W i, W j⟫_ℝ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    simp only [← Finset.mul_sum, ← Finset.sum_mul, ← pow_two, ← inner_sum,
      ← sum_inner, real_inner_self_eq_norm_sq] at hsum
    exact hsum.trans (le_add_of_nonneg_right (sq_nonneg _))
  · push_neg at diag
    obtain ⟨i, hi⟩ := diag
    let a := z i
    let b : ℝ := ∑ j ∈ (Finset.univ.erase i), z j
    let U : E := ∑ j ∈ (Finset.univ.erase i), W j
    have ha : 0 < a := by
      by_contra! h
      have hh : z i = 0 := le_antisymm h (hz i)
      rw [hh] at hi
      exact (not_lt_of_ge (sq_nonneg _)) (by simpa using hi)
    have hb : 0 ≤ b := Finset.sum_nonneg fun j _ => hz j
    have hy : (∑ j, z j) = a+b := by
      exact (Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)).symm
    have hW : (∑ j, W j) = W i + U := by
      exact (Finset.add_sum_erase Finset.univ W (Finset.mem_univ i)).symm
    have hab : a*b ≤ ⟪W i,U⟫_ℝ := by
      simp only [a, b, U, Finset.mul_sum, inner_sum]
      exact Finset.sum_le_sum fun j hj => cross i j (Finset.mem_erase.mp hj).1.symm
    have hn := real_inner_le_norm (W i) U
    have cap : (max (a-b) 0)^2 ≤ (max (2*m-(a+b)) 0)^2 := by
      apply pow_le_pow_left₀ (le_max_right _ _)
      exact max_le_max (by have h := hm i; change a ≤ m at h; linarith) le_rfl
    rw [hy, hW]
    have hexpand : ‖W i + U‖^2 = ‖W i‖^2+2*⟪W i,U⟫_ℝ+‖U‖^2 :=
      norm_add_sq_real _ _
    by_cases hzero : ‖W i‖ = 0
    · have hbb : b = 0 := by
        rw [hzero, zero_mul] at hn
        exact le_antisymm (nonpos_of_mul_nonpos_right (hab.trans hn) ha) hb
      have hadd := sq_nonneg ‖W i + U‖
      simp only [hbb, add_zero, sub_zero, max_eq_left ha.le] at cap ⊢
      linarith
    · let s := (‖W i‖ / a)^2
      have hwi : 0 < ‖W i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hs : 0 < s := sq_pos_of_pos (div_pos hwi ha)
      have habs : a*b ≤ ‖W i‖ * ‖U‖ := hab.trans hn
      have hs₁ : s ≤ 1 := by
        have hn' : ‖W i‖ ≤ a := by nlinarith [norm_nonneg (W i)]
        have hdiv : ‖W i‖ / a ≤ 1 := (div_le_iff₀ ha).mpr (by simpa using hn')
        simpa [s] using pow_le_pow_left₀ (div_nonneg hwi.le ha.le) hdiv 2
      have hsq := pow_le_pow_left₀ (mul_nonneg ha.le hb) habs 2
      have hq : b^2 / s ≤ ‖U‖^2 := by
        apply (div_le_iff₀ hs).mpr
        dsimp [s]
        rw [div_pow]
        have hr : ‖U‖ ^ 2 * (‖W i‖ ^ 2 / a ^ 2) = (‖W i‖ ^ 2 * ‖U‖ ^ 2) / a^2 := by ring
        rw [hr]
        apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
        simpa only [mul_pow, mul_comm] using hsq
      have hv : a^2*s = ‖W i‖^2 := by dsimp [s]; field_simp
      have hmin := PartiteArithmetic.one_low_norm_minimum a b s ha.le hb hs hs₁
      have hre : a^2*(s-1)+b^2*(1/s-1) = ‖W i‖^2-a^2+b^2/s-b^2 := by
        rw [← hv]; ring
      rw [hre] at hmin
      rw [hexpand]
      nlinarith only [hmin, hq, hab, cap]

#print axioms transversal_vector_moment
end LeanSuite.PartiteVectorMoment
