import Suite.RankV10MaximalMinorSyzygy
import Mathlib.Algebra.Polynomial.RingDivision

open scoped Matrix BigOperators Polynomial
namespace PPTRank
set_option maxHeartbeats 1800000

/-- Each column carrying a common factor contributes one literal copy
of that factor to the determinant. This applies without unit/rank
assumptions and on any selected subset of columns. -/
theorem determinant_divisible_by_power_from_columns
    {R K : Type*} [CommRing R] [Fintype K] [DecidableEq K]
    (A : Matrix K K R) (p : R) (S : Finset K)
    (h : ∀ i j, j ∈ S → p ∣ A i j) :
    p^S.card ∣ A.det := by
  classical
  let d (j : K) := if j ∈ S then p else 1
  have hfactor (i j : K) : ∃ c, A i j = c * d j := by
    by_cases hj : j ∈ S
    · obtain ⟨c,hc⟩ := h i j hj
      exact ⟨c,by simpa only [d,if_pos hj,mul_comm] using hc⟩
    · exact ⟨A i j,by simp [d,hj]⟩
  choose c hc using hfactor
  let C : Matrix K K R := Matrix.of c
  have hC : A = C * Matrix.diagonal d := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal]
    exact hc i j
  have hd : (Matrix.diagonal d).det = p^S.card := by
    rw [Matrix.det_diagonal]
    change (∏ j, if j ∈ S then p else 1) = _
    rw [← Finset.prod_filter]
    simp
  exact ⟨C.det,by rw [hC,Matrix.det_mul,hd,mul_comm]⟩

/-- At a normalized pencil coordinate where k kernel columns vanish,
every maximal minor vanishes to order at least k in that affine
direction. The conclusion is literal polynomial divisibility. -/
theorem actual_maximal_minors_have_kernel_lower_order
    {R I K : Type*} [CommRing R]
    [Fintype K] [DecidableEq K]
    (A B : Matrix I K R) (S : Finset K)
    (h : ∀ i j, j ∈ S → A i j = 0)
    (rows : K → I) :
    (Polynomial.X : R[X])^S.card ∣
      ((Matrix.of fun i j => Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j) :
        Matrix I K R[X]).submatrix rows id).det := by
  apply determinant_divisible_by_power_from_columns _ _ S
  intro i j hj
  change (Polynomial.X : R[X]) ∣ Polynomial.C (A (rows i) j) + Polynomial.X * Polynomial.C (B (rows i) j)
  rw [h _ _ hj,map_zero,zero_add]
  exact dvd_mul_right _ _

#print axioms determinant_divisible_by_power_from_columns
#print axioms actual_maximal_minors_have_kernel_lower_order
end PPTRank
