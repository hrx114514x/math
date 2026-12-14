import Suite.RankV10MaximalMinorIdealChanges

open scoped Matrix BigOperators
namespace PPTRank
set_option maxHeartbeats 2200000

/-- The actual block-diagonal 1⊕Q appropriate to an augmented matrix's
first-column convention. -/
def columnChangeLift {R : Type*} [CommRing R] {n : ℕ} (Q : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i => Fin.cases (Fin.cons 1 (fun _ => 0))
    (fun k => Fin.cons 0 (Q k)) i

theorem column_change_lift_det {R : Type*} [CommRing R] {n : ℕ} (Q : Matrix (Fin n) (Fin n) R) :
    (columnChangeLift Q).det = Q.det := by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  have he : (columnChangeLift Q).submatrix (0 : Fin (n+1)).succAbove Fin.succ = Q := by
    ext i j
    simp [columnChangeLift,Fin.zero_succAbove]
  rw [he]
  simp [columnChangeLift]

theorem augment_column_mul_column_change_lift
    {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin n) R) (Q : Matrix (Fin n) (Fin n) R)
    (b : Fin (n+1) → R) :
    augmentColumn A b * columnChangeLift Q = augmentColumn (A*Q) b := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [columnChangeLift,augmentColumn]
  · simp [columnChangeLift,augmentColumn,Matrix.mul_apply]

/-- Local invertible column changes preserve the literal maximal-minor
ideal. Together with row changes this gives the elementary operations
for removing invertible pivot blocks in local calculations. -/
theorem maximal_minor_ideal_invariant_under_invertible_column_change
    {R : Type*} [CommRing R] {n : ℕ} (Q : Matrix (Fin n) (Fin n) R) [Invertible Q]
    (A : Matrix (Fin (n+1)) (Fin n) R) :
    signedMaximalMinorIdeal (A*Q) = signedMaximalMinorIdeal A := by
  have hle (P : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin (n+1)) (Fin n) R) :
      signedMaximalMinorIdeal (B*P) ≤ signedMaximalMinorIdeal B := by
    intro x hx
    rw [signed_maximal_minor_ideal_eq_range] at hx
    obtain ⟨b,rfl⟩ := hx
    rw [signed_maximal_minor_functional_apply,← augment_column_mul_column_change_lift,
      Matrix.det_mul,column_change_lift_det,mul_comm]
    apply Ideal.mul_mem_left
    rw [signed_maximal_minor_ideal_eq_range]
    exact ⟨b,signed_maximal_minor_functional_apply B b⟩
  apply le_antisymm (hle Q A)
  have h := hle (⅟ Q) (A*Q)
  rwa [Matrix.mul_assoc,mul_invOf_self,Matrix.mul_one] at h

#print axioms column_change_lift_det
#print axioms maximal_minor_ideal_invariant_under_invertible_column_change
end PPTRank
