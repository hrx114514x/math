import Suite.PPTV15ChoiPT

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {A D B : Type} [Fintype A] [Fintype D] [Fintype B]
variable [DecidableEq A] [DecidableEq D] [DecidableEq B]

def preCongruence (P : Matrix D A ℂ) : Matrix A A ℂ→ₗ[ℂ]Matrix D D ℂ where
  toFun X := P.map star * X * Pᵀ
  map_add' X Y := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul,smul_mul_assoc]

theorem preCongruence_unit (P : Matrix D A ℂ) (i j : A) (d e : D) :
    preCongruence P (Matrix.stdBasisMatrix i j 1) d e=star (P d i)*P e j := by
  change ((P.map star)*Matrix.stdBasisMatrix i j (1:ℂ)*Pᵀ) d e=_
  simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.transpose_apply,Matrix.stdBasisMatrix,
    Matrix.of_apply]
  have h (r : A) : (∑ s, star (P d s)*(if i=s ∧ j=r then 1 else 0)) =
      if j=r then star (P d i) else 0 := by
    by_cases he : j=r
    · subst r
      simp only [and_true,if_true]
      rw [Finset.sum_eq_single i]
      · simp
      · intro s _ hs
        simp [Ne.symm hs]
      · simp
    · simp [he]
  simp_rw [h]
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem productCompression_explicit (P : Matrix D A ℂ) (X : Matrix (D×B) (D×B) ℂ) :
    ((P ⊗ₖ (1:Matrix B B ℂ))ᴴ*X*(P ⊗ₖ (1:Matrix B B ℂ))) =
      entryContract (PPTChoi.choi (preCongruence P)) X := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,
    Matrix.kronecker_apply,Matrix.one_apply,entryContract,Matrix.of_apply,PPTChoi.choi,
    preCongruence_unit,Fintype.sum_prod_type]
  have e (d d' : D) :
      (∑ y : B, star (P d a*(if y=b then 1 else 0))*X (d,y) (d',b')) =
        star (P d a)*X (d,b) (d',b') := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  have he (d' : D) :
      (∑ y' : B, (∑ d : D, ∑ y : B, star (P d a*(if y=b then 1 else 0))*X (d,y) (d',y'))*
        (P d' a'*(if y'=b' then 1 else 0))) =
      (∑ d : D, star (P d a)*X (d,b) (d',b'))*P d' a' := by
    rw [Finset.sum_eq_single b']
    · simp only [if_true,mul_one,e]
    · intro y' _ hy; simp [hy]
    · simp
  simp_rw [he,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro d' _
  ring

/-- The actual non-isometric first-party compression is a genuine
pre-composition by a CP congruence map in input-first Choi
coordinates. -/
theorem choi_compress_via_preCongruence (P : Matrix D A ℂ)
    (G : Matrix D D ℂ→ₗ[ℂ]Matrix B B ℂ) :
    PPTChoi.choi (G.comp (preCongruence P)) =
      (P ⊗ₖ (1:Matrix B B ℂ))ᴴ*PPTChoi.choi G*(P ⊗ₖ (1:Matrix B B ℂ)) := by
  rw [entryContract_from_Choi,productCompression_explicit]

#print axioms choi_compress_via_preCongruence
end
end LeanSuite.PPTSlot
