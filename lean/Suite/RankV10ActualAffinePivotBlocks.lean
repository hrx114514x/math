import Suite.RankV10AffineCoordinateBasisChange
import Suite.RankV10BinaryNormalCofactorLeading

namespace PPTRank
open MvPolynomial
open scoped Matrix
set_option maxHeartbeats 2300000

/-- The split basis realizes the literal affine matrix required by
the block-minor proof, with normal coefficients exactly the induced
maps from the kernel to the quotient of the evaluated slice. -/
theorem actual_affine_pencil_pivot_blocks
    {B F : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F] {p k : ℕ}
    (T U V : B →ₗ[ℂ] F)
    (rB : Basis (Fin p) ℂ (LinearMap.range T))
    (kB : Basis (Fin k) ℂ (LinearMap.ker T))
    (qB : Basis (Fin (k+1)) ℂ (F ⧸ LinearMap.range T)) :
    let S (W : B →ₗ[ℂ] F) : LinearMap.ker T →ₗ[ℂ] (F ⧸ LinearMap.range T) :=
      (LinearMap.range T).mkQ.comp (W.comp (LinearMap.ker T).subtype)
    let M₀ := LinearMap.toMatrix kB qB (S U)
    let M₁ := LinearMap.toMatrix kB qB (S V)
    ∃ (b : Basis (Fin p ⊕ Fin k) ℂ B) (f : Basis (Fin p ⊕ Fin (k+1)) ℂ F)
      (P : Matrix (Fin p) (Fin p) (MvPolynomial (Fin 2) ℂ))
      (B' : Matrix (Fin p) (Fin k) (MvPolynomial (Fin 2) ℂ))
      (C' : Matrix (Fin (k+1)) (Fin p) (MvPolynomial (Fin 2) ℂ)),
      affineCoordinatePencil b f T U V = Matrix.fromBlocks P B' C' (homogeneousBinaryBlock M₀ M₁) ∧
      (∀ i j, eval 0 (P i j-(1 : Matrix (Fin p) (Fin p) (MvPolynomial (Fin 2) ℂ)) i j) = 0) ∧
      (∀ i j, eval 0 (B' i j) = 0) ∧ (∀ i j, eval 0 (C' i j) = 0) := by
  classical
  dsimp only
  obtain ⟨b,f,hK,hQ,hT⟩ := actual_slice_has_pivot_bases T rB kB qB
  let A := affineCoordinatePencil b f T U V
  let P := A.submatrix Sum.inl Sum.inl
  let B' := A.submatrix Sum.inl Sum.inr
  let C' := A.submatrix Sum.inr Sum.inl
  have hZ (i : Fin k) : T (b (Sum.inr i)) = 0 := hK i ▸ (kB i).2
  have hZ' (i : Fin k) : T (kB i : B) = 0 := (kB i).2
  have hEval (i j) : eval 0 (A i j) = f.repr (T (b j)) i := by
    simp [A,affineCoordinatePencil,LinearMap.toMatrix_apply,smul_eq_mul]
  refine ⟨b,f,P,B',C',?_,?_,?_,?_⟩
  · apply Matrix.ext
    rintro (i|i) (j|j)
    · rfl
    · rfl
    · rfl
    · simp only [affineCoordinatePencil,Matrix.fromBlocks_apply₂₂,Matrix.map_apply,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul,homogeneousBinaryBlock,Matrix.of_apply,LinearMap.toMatrix_apply,
        hZ,hZ',map_zero,Finsupp.zero_apply,map_zero,zero_add,hK,hQ,LinearMap.comp_apply,Submodule.subtype_apply]
      ring
  · intro i j
    change eval 0 (A (Sum.inl i) (Sum.inl j) - _) = _
    rw [map_sub,hEval,hT,Basis.repr_self]
    by_cases hij : i = j
    · subst j
      simp [Matrix.one_apply]
    · simp [Matrix.one_apply,hij,Ne.symm hij]
  · intro i j
    change eval 0 (A (Sum.inl i) (Sum.inr j)) = _
    rw [hEval,hZ,map_zero,Finsupp.zero_apply]
  · intro i j
    change eval 0 (A (Sum.inr i) (Sum.inl j)) = _
    rw [hEval,hT,Basis.repr_self]
    simp

#print axioms actual_affine_pencil_pivot_blocks
end PPTRank
