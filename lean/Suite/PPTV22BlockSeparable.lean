import Suite.PPTV15BistochChoiSum
import Suite.PPTV15SeparableLocalCongruence

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "K" => (Σ i,H i)

def oneBlockInclusion (i : I) : Matrix K (H i) ℂ :=
  LeanSuite.GlueV10.coordinateSlice (Sigma.mk i)

theorem blockInclusion_kronecker (i j : I) :
    (oneBlockInclusion H i ⊗ₖ oneBlockInclusion H j)=
      LeanSuite.GlueV10.coordinateSlice (pairBlockEmbed H i j) := by
  ext ⟨p,p'⟩ ⟨q,q'⟩
  simp only [oneBlockInclusion,Matrix.kroneckerMap_apply,LeanSuite.GlueV10.coordinateSlice,
    Matrix.submatrix_apply,id_eq,Matrix.one_apply,pairBlockEmbed,Prod.mk.injEq]
  split <;> split <;> simp_all

theorem pairBlockLift_separable (i j : I)
    (X : Matrix (H i×H j) (H i×H j) ℂ) (h : productSeparable X) :
    productSeparable (pairBlockLift H i j X) := by
  unfold pairBlockLift
  rw [← blockInclusion_kronecker H i j]
  exact productSeparable_localCongruences _ _ _ h

theorem assembled_choi_separable_of_blocks (G : ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ)
    (h : ∀ i j, productSeparable (PPTChoi.choi (G i j))) :
    productSeparable (PPTChoi.choi (assembledBlockLinearMap H G)) := by
  rw [assembled_choi_eq_sum]
  exact productSeparable_sum_finite Finset.univ _ (fun ij _ =>
    pairBlockLift_separable H ij.1 ij.2 _ (h ij.1 ij.2))


theorem kronecker_projection (i j : I) :
    (((oneBlockInclusion H i)ᴴ ⊗ₖ (oneBlockInclusion H j)ᴴ)) =
      (LeanSuite.GlueV10.coordinateSlice (pairBlockEmbed H i j))ᴴ := by
  rw [← blockInclusion_kronecker H i j]
  ext p q
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

theorem coordinateSlice_compress (i j : I) (X : Matrix (K×K) (K×K) ℂ) :
    let E := LeanSuite.GlueV10.coordinateSlice (pairBlockEmbed H i j)
    Eᴴ*X*E = X.submatrix (pairBlockEmbed H i j) (pairBlockEmbed H i j) := by
  dsimp only
  ext p q
  simp only [LeanSuite.GlueV10.coordinateSlice,Matrix.mul_apply,Matrix.submatrix_apply,
    Matrix.conjTranspose_apply,id_eq,Matrix.one_apply]
  rw [Finset.sum_eq_single (pairBlockEmbed H i j q)]
  · simp only [if_true,mul_one]
    rw [Finset.sum_eq_single (pairBlockEmbed H i j p)]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem assembled_choi_separable_blocks (G : ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ)
    (h : productSeparable (PPTChoi.choi (assembledBlockLinearMap H G))) (i j : I) :
    productSeparable (PPTChoi.choi (G i j)) := by
  have hh := productSeparable_localCongruences (oneBlockInclusion H i)ᴴ
    (oneBlockInclusion H j)ᴴ _ h
  have e : (PPTChoi.choi (assembledBlockLinearMap H G)).submatrix
      (pairBlockEmbed H i j) (pairBlockEmbed H i j) = PPTChoi.choi (G i j) := by
    ext p q
    exact assembled_choi_inside H G i j p q
  rw [kronecker_projection,Matrix.conjTranspose_conjTranspose,coordinateSlice_compress,e] at hh
  exact hh

#print axioms assembled_choi_separable_of_blocks
#print axioms assembled_choi_separable_blocks
end
end LeanSuite.PPTSlot
