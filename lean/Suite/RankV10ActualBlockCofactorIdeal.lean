import Suite.RankV10BlockCofactorLeading
import Suite.RankV10BinaryPencilCofactors

namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 2300000

private theorem arbitrary_row_deletion_det_mem_actual_minor_ideal
    {R K : Type*} [CommRing R] [Fintype K] [DecidableEq K] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin n) R) (c : K ≃ Fin n) (f : K → Fin (n+1))
    (hf : Function.Injective f) (j : Fin (n+1)) (hj : ∀ z, f z ≠ j) :
    (A.submatrix f c).det ∈ signedMaximalMinorIdeal A := by
  classical
  choose g hg using fun z => Fin.exists_succAbove_eq (hj z)
  have hgInj : Function.Injective g := fun a b h => hf ((hg a).symm.trans ((congrArg j.succAbove h).trans (hg b)))
  have hgSurj : Function.Surjective g := by
    by_contra hn
    have ht := Fintype.card_lt_of_injective_not_surjective g hgInj hn
    rw [Fintype.card_congr c] at ht
    exact (lt_irrefl _) ht
  let e := Equiv.ofBijective g ⟨hgInj,hgSurj⟩
  let σ : Equiv.Perm (Fin n) := c.symm.trans e
  let D := A.submatrix j.succAbove id
  have hEq : A.submatrix f c = (D.submatrix σ id).submatrix c c := by
    ext a b
    change A (f a) (c b) = A (j.succAbove (σ (c a))) (c b)
    simp only [σ,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact congrArg (fun k => A k (c b)) (hg a).symm
  have hm : (-1:R)^(j:ℕ) * D.det ∈ signedMaximalMinorIdeal A :=
    Ideal.subset_span ⟨j,rfl⟩
  have hD : D.det ∈ signedMaximalMinorIdeal A := by
    have hc := (signedMaximalMinorIdeal A).mul_mem_left ((-1:R)^(j:ℕ)) hm
    rwa [← mul_assoc,← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul] at hc
  rw [hEq,Matrix.det_submatrix_equiv_self,Matrix.det_permute]
  exact (signedMaximalMinorIdeal A).mul_mem_left _ hD

/-- All actual normal-block signed cofactors belong to the leading
classes of the original (p+k+1) by (p+k) pencil. The row/column
indexing may be any equivalence. -/
theorem normal_block_cofactors_mem_full_minor_ideal_add_next_power
    {R : Type*} [CommRing R] {p k : ℕ}
    (m : Ideal R) (P : Matrix (Fin p) (Fin p) R)
    (B : Matrix (Fin p) (Fin k) R) (C : Matrix (Fin (k+1)) (Fin p) R)
    (D : Matrix (Fin (k+1)) (Fin k) R)
    (row : (Fin p ⊕ Fin (k+1)) ≃ Fin (p+k+1))
    (col : (Fin p ⊕ Fin k) ≃ Fin (p+k))
    (hP : ∀ i j, P i j-(1 : Matrix (Fin p) (Fin p) R) i j ∈ m)
    (hB : ∀ i j, B i j ∈ m) (hC : ∀ i j, C i j ∈ m) (hD : ∀ i j, D i j ∈ m) :
    let A := Matrix.reindex row col (Matrix.fromBlocks P B C D)
    ∀ j : Fin (k+1), signedTallMaximalMinors D j ∈ signedMaximalMinorIdeal A ⊔ m^(k+1) := by
  classical
  dsimp only
  let A := Matrix.reindex row col (Matrix.fromBlocks P B C D)
  intro j
  let r : Fin p ⊕ Fin k → Fin (p+k+1) := row ∘ Sum.map id j.succAbove
  have hr : Function.Injective r := row.injective.comp (Sum.map_injective.mpr ⟨(fun _ _ h => h), Fin.succAbove_right_injective⟩)
  have hra (z : Fin p ⊕ Fin k) : r z ≠ row (Sum.inr j) := by
    intro h
    have H := row.injective h
    cases z with
    | inl a => cases H
    | inr b => exact Fin.succAbove_ne j b (Sum.inr.inj H)
  have hminor := arbitrary_row_deletion_det_mem_actual_minor_ideal A col r hr _ hra
  have he : A.submatrix r col = Matrix.fromBlocks P B (C.submatrix j.succAbove id)
      (D.submatrix j.succAbove id) := by
    ext a b
    cases a <;> cases b <;> simp [A,r,Matrix.reindex_apply]
  have hd := actual_block_determinant_congr_leading m P B
    (C.submatrix j.succAbove id) (D.submatrix j.succAbove id) hP hB
    (fun i l => hC _ _) (fun i l => hD _ _)
  rw [he] at hminor
  let I := signedMaximalMinorIdeal A
  have hfinal : (D.submatrix j.succAbove id).det ∈ I ⊔ m^(k+1) := by
    apply Submodule.mem_sup.mpr
    refine ⟨_,hminor,_,(m^(k+1)).neg_mem hd,?_⟩
    abel
  exact (I ⊔ m^(k+1)).mul_mem_left _ hfinal

#print axioms normal_block_cofactors_mem_full_minor_ideal_add_next_power
end PPTRank
