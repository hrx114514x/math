import Suite.RankV10MaximalMinorColumnChanges

namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 1600000

/-- Exactly k vanishing columns at a point force the determinant into
the kth power of the point ideal, without any analytic hypothesis. -/
theorem determinant_mem_ideal_column_power
    {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]
    (I : Ideal R) (M : Matrix J J R) (S : Finset J)
    (hS : ∀ i j, j ∈ S → M i j ∈ I) :
    M.det ∈ I^S.card := by
  classical
  rw [Matrix.det_apply]
  apply Submodule.sum_mem
  intro e _
  rw [Units.smul_def,zsmul_eq_mul]
  apply Ideal.mul_mem_left
  have hprod : ∀ j : J, M (e j) j ∈ (if j ∈ S then I else ⊤) := by
    intro j
    by_cases hj : j ∈ S <;> simp [hj,hS _ _]
  have h := Ideal.prod_mem_prod (s := (Finset.univ : Finset J)) (fun j _ => hprod j)
  have hI : (∏ j : J, if j ∈ S then I else ⊤) = I^S.card := by
    have hs : ∏ j ∈ S, I = I^S.card := by simp
    rw [← hs]
    simp only [← Ideal.one_eq_top]
    rw [← Finset.prod_filter]
    congr 1
    simp
  simpa [hI] using h

/-- A square invertible column change exposing k vanishing columns
gives the order-k inclusion for the literal maximal-minor ideal of
the original tall matrix, not merely the transformed one. -/
theorem maximal_minors_mem_ideal_power_after_column_change
    {R : Type*} [CommRing R] {n : ℕ}
    (I : Ideal R) (A : Matrix (Fin (n+1)) (Fin n) R)
    (P : Matrix (Fin n) (Fin n) R) [Invertible P]
    (S : Finset (Fin n)) (hS : ∀ i j, j ∈ S → (A*P) i j ∈ I) :
    signedMaximalMinorIdeal A ≤ I^S.card := by
  rw [← maximal_minor_ideal_invariant_under_invertible_column_change P A]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply Ideal.mul_mem_left
  exact determinant_mem_ideal_column_power I _ S (fun r j hj => hS (i.succAbove r) j hj)

#print axioms determinant_mem_ideal_column_power
#print axioms maximal_minors_mem_ideal_power_after_column_change
end PPTRank
