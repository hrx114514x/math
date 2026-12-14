import Suite.RankV10ExtraZeroPreservesLine
import Suite.RankV10LineExcludesCommonFactor
import Suite.RankV10CoprimeHilbertDefect
import Suite.RankV10TallInjectiveHasMaximalMinor

open scoped Matrix BigOperators
namespace PPTRank
set_option maxHeartbeats 2400000

noncomputable def actualLinearPencilMatrix
    {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {n : ℕ} (a : Basis (Fin 3) ℂ A) (b : Basis (Fin n) ℂ B)
    (C : A →ₗ[ℂ] B →ₗ[ℂ] (Fin (n+1) → ℂ)) :
    Matrix (Fin (n+1)) (Fin n) (MvPolynomial (Fin 3) ℂ) :=
  Matrix.of fun i j => ∑ k : Fin 3, MvPolynomial.C (C (a k) (b j) i) * MvPolynomial.X k

theorem actual_linear_pencil_entries_homogeneous
    {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {n : ℕ} (a : Basis (Fin 3) ℂ A) (b : Basis (Fin n) ℂ B)
    (C : A →ₗ[ℂ] B →ₗ[ℂ] (Fin (n+1) → ℂ)) (i : Fin (n+1)) (j : Fin n) :
    ((actualLinearPencilMatrix a b C) i j).IsHomogeneous 1 := by
  simp only [actualLinearPencilMatrix,Matrix.of_apply]
  apply MvPolynomial.IsHomogeneous.sum
  intro k _
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

theorem actual_linear_pencil_eval
    {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {n : ℕ} (a : Basis (Fin 3) ℂ A) (b : Basis (Fin n) ℂ B)
    (C : A →ₗ[ℂ] B →ₗ[ℂ] (Fin (n+1) → ℂ)) (x : A) (y : B) :
    ((actualLinearPencilMatrix a b C).map (MvPolynomial.eval (a.equivFun x))) *ᵥ (b.equivFun y) =
      C x y := by
  have hx := a.sum_equivFun x
  have hy := b.sum_equivFun y
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,actualLinearPencilMatrix,Matrix.of_apply,
    map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  conv_rhs => rw [← hx,← hy]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- If a literal three-variable pencil has injective slices on one
projective line, the actual homogeneous cofactor quotient has the
expected Hilbert defect in every indicated grade, even if other
slices of the projected map degenerate in new locations. -/
theorem literal_pencil_hilbert_defect_of_injective_projective_line
    {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {n : ℕ} (a : Basis (Fin 3) ℂ A) (b : Basis (Fin n) ℂ B)
    (C : A →ₗ[ℂ] B →ₗ[ℂ] (Fin (n+1) → ℂ))
    (u v : A) (hu : ∀ t : ℂ, u + t • v ≠ 0) (hv : ∀ t : ℂ, t • u + v ≠ 0)
    (hLine : ∀ (r s : ℂ), r • u + s • v ≠ 0 →
      Function.Injective (C (r • u + s • v))) (d : ℕ) :
    let M := actualLinearPencilMatrix a b C
    let hM := actual_linear_pencil_entries_homogeneous a b C
    Module.finrank ℂ ((MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (d+n+1)) ⧸
      LinearMap.range (gradedMaximalMinorMap M hM d)) = (n+1).choose 2 := by
  dsimp only
  let M := actualLinearPencilMatrix a b C
  let hM := actual_linear_pencil_entries_homogeneous a b C
  let P (j : Fin (n+1)) := (M.submatrix j.succAbove id).det
  have hHom (j : Fin (n+1)) : (P j).IsHomogeneous n := by
    simpa using determinant_of_homogeneous_linear_forms (M.submatrix j.succAbove id)
      (fun i k => hM _ _)
  have hline (r s : ℂ) (h : r • a.equivFun u + s • a.equivFun v ≠ 0) :
      ∃ j, MvPolynomial.eval (r • a.equivFun u + s • a.equivFun v) (P j) ≠ 0 := by
    rw [← map_smul,← map_smul,← map_add] at h ⊢
    let x := r • u + s • v
    have h0 : x ≠ 0 := fun h0 => h (by simp [x] at h0; simp [h0])
    have hi := hLine r s h0
    have H : Function.Injective (M.map (MvPolynomial.eval (a.equivFun x))).mulVec := by
      intro p q hpq
      obtain ⟨p,rfl⟩ := b.equivFun.surjective p
      obtain ⟨q,rfl⟩ := b.equivFun.surjective q
      exact congrArg b.equivFun (hi (by
        simpa only [M,actual_linear_pencil_eval] using hpq))
    obtain ⟨j,hj⟩ := injective_tall_matrix_has_actual_nonzero_maximal_minor _ H
    refine ⟨j,?_⟩
    change MvPolynomial.eval (a.equivFun x) (P j) ≠ 0
    dsimp only [P]
    rwa [RingHom.map_det]
  have hcop := homogeneous_family_nonvanishing_on_projective_line_is_coprime P (fun _ => n) hHom
    (a.equivFun u) (a.equivFun v)
    (fun t h => hu t (a.equivFun.injective (by simpa using h)))
    (fun t h => hv t (a.equivFun.injective (by simpa using h))) hline
  obtain ⟨j,hj⟩ := hline 1 0 (by simpa using hu 0)
  have hj' : P j ≠ 0 := fun h => hj (by rw [h,map_zero])
  exact three_variable_maximal_minor_graded_hilbert_defect_coprime d M hM j hj' hcop

#print axioms actual_linear_pencil_eval
#print axioms literal_pencil_hilbert_defect_of_injective_projective_line
end PPTRank
