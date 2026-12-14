import Mathlib.Tactic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

namespace PPTInverseRobust
open scoped Matrix BigOperators

/-- An integer-scaled inverse certificate proves a matrix with at most
unit entrywise perturbation injective, also on complex vectors. -/
theorem injective_of_certificate {n : ℕ} (Y N R : Matrix (Fin n) (Fin n) ℂ)
    (d : ℂ) (hRN : R * N = d • 1)
    (hR : ∀ i, (n:ℝ)*(∑ j, ‖R i j‖) < ‖d‖)
    (hY : ∀ i j, ‖Y i j - N i j‖ ≤ 1)
    (x : Fin n → ℂ) (hx : Y.mulVec x = 0) : x = 0 := by
  classical
  by_contra hn
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    apply hn
    funext k
    exact h k
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun j => ‖x j‖) ⟨j,Finset.mem_univ j⟩
  let m := ‖x i‖
  have hm : 0 < m := (norm_pos_iff.mpr hj).trans_le (hmax j (Finset.mem_univ j))
  have nxb (k : Fin n) : ‖N.mulVec x k‖ ≤ (n : ℝ)*m := by
    have he : (N-Y).mulVec x = N.mulVec x := by rw [Matrix.sub_mulVec,hx,sub_zero]
    rw [← he]
    change ‖∑ j, (N k j-Y k j)*x j‖ ≤ _
    calc
      _ ≤ ∑ j, ‖(N k j-Y k j)*x j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, m := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul]
        have hz : ‖N k l-Y k l‖ ≤ 1 := by simpa only [norm_sub_rev] using hY k l
        exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hmax l (Finset.mem_univ l))
      _ = _ := by simp
  have hvec : R.mulVec (N.mulVec x) = d • x := by
    rw [Matrix.mulVec_mulVec,hRN,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  have hstep : ‖R.mulVec (N.mulVec x) i‖ ≤ (n : ℝ) * (∑ j, ‖R i j‖)*m := by
    change ‖∑ j, R i j * N.mulVec x j‖ ≤ _
    calc
      _ ≤ ∑ j, ‖R i j * N.mulVec x j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖R i j‖ * ((n:ℝ)*m) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (nxb j) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  rw [hvec, Pi.smul_apply, smul_eq_mul, norm_mul] at hstep
  exact (not_lt_of_ge hstep) (mul_lt_mul_of_pos_right (hR i) hm)

#print axioms injective_of_certificate
end PPTInverseRobust
