import Suite.RankV10WeightedMinorLead

namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 2100000

/-- Keeping all linear kernel columns and replacing the pivot columns
by their actual constant values yields each residual cofactor modulo
the next power. Neither a local matrix inverse nor analytic limits are
used. -/
theorem actual_block_determinant_congr_leading {R : Type*} [CommRing R] {p k : ℕ}
    (m : Ideal R) (P : Matrix (Fin p) (Fin p) R)
    (B : Matrix (Fin p) (Fin k) R) (C : Matrix (Fin k) (Fin p) R)
    (D : Matrix (Fin k) (Fin k) R)
    (hP : ∀ i j, P i j-(1 : Matrix (Fin p) (Fin p) R) i j ∈ m)
    (hB : ∀ i j, B i j ∈ m) (hC : ∀ i j, C i j ∈ m) (hD : ∀ i j, D i j ∈ m) :
    (Matrix.fromBlocks P B C D).det - D.det ∈ m^(k+1) := by
  classical
  let w : Fin p ⊕ Fin k → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hw : (∑ j, w j) = k := by simp [w,Fintype.sum_sum_type]
  have hM := determinant_congr_mod_weighted_next_power m w
    (Matrix.fromBlocks P B C D) (Matrix.fromBlocks 1 B 0 D)
    (by rintro (i|i) (j|j) <;> simp [w,hB,hD])
    (by rintro (i|i) (j|j) <;> simp [w,hB,hD])
    (by rintro (i|i) (j|j) <;> simp [w,hP,hC])
  rw [hw,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul] at hM
  exact hM

#print axioms actual_block_determinant_congr_leading
end PPTRank
