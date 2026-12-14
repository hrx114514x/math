import Suite.PPTV15ChoiRealization
import Suite.PPTV15CompressionPT

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker
noncomputable section
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

theorem choi_injective_actual {G H : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ}
    (h : PPTChoi.choi G=PPTChoi.choi H) : G=H := by
  apply LinearMap.ext
  intro M
  have hp (i j : A) : G (Matrix.stdBasisMatrix i j 1)=H (Matrix.stdBasisMatrix i j 1) := by
    ext r s
    exact congrFun (congrFun h (i,r)) (j,s)
  rw [Matrix.matrix_eq_sum_stdBasisMatrix M]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have e : Matrix.stdBasisMatrix i j (M i j)=(M i j)•Matrix.stdBasisMatrix i j (1:ℂ) := by
    ext r s
    by_cases h : i=r ∧ j=s <;> simp [Matrix.stdBasisMatrix,h,smul_eq_mul]
  rw [e,map_smul,map_smul,hp]

theorem mapFromChoi_entryContract (X : Matrix (A×B) (A×B) ℂ) (Y : Matrix (B×C) (B×C) ℂ) :
    mapFromChoi (entryContract X Y)=(mapFromChoi Y).comp (mapFromChoi X) := by
  apply choi_injective_actual
  rw [choi_mapFromChoi,choi_prepend_actual]

theorem entryContract_assoc_actual (X : Matrix (A×B) (A×B) ℂ) (Y : Matrix (B×C) (B×C) ℂ)
    (Z : Matrix (C×D) (C×D) ℂ) :
    entryContract (entryContract X Y) Z=entryContract X (entryContract Y Z) := by
  have inj : Function.Injective (mapFromChoi (A:=A) (B:=D)) := by
    intro u v eq
    have e := congrArg PPTChoi.choi eq
    simpa only [choi_mapFromChoi] using e
  apply inj
  simp only [mapFromChoi_entryContract]
  rfl

theorem firstCompression_entryContract_left (P : Matrix B A ℂ) (X : Matrix (B×C) (B×C) ℂ)
    (Y : Matrix (C×D) (C×D) ℂ) :
    firstCompression P (entryContract X Y)=entryContract (firstCompression P X) Y := by
  simp only [firstCompression,productCompression_explicit,entryContract_assoc_actual]

#print axioms entryContract_assoc_actual
#print axioms firstCompression_entryContract_left
end
end LeanSuite.PPTSlot
