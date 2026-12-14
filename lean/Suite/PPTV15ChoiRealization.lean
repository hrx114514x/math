import Suite.PPTV15ChoiPT
import Suite.PPTV15TensorComposition
import Suite.PPTV15RationalTransitionClosure

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B C T : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype T]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The actual complex linear map specified by a finite Choi matrix. -/
def mapFromChoi (X : Matrix (A×B) (A×B) ℂ) : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ where
  toFun M := Matrix.of (fun b b' => ∑ i, ∑ j, M i j*X (i,b) (j,b'))
  map_add' M N := by ext i j; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c M := by ext i j; simp [Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem choi_mapFromChoi (X : Matrix (A×B) (A×B) ℂ) : PPTChoi.choi (mapFromChoi X)=X := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  unfold PPTChoi.choi mapFromChoi
  simp only [Matrix.of_apply,LinearMap.coe_mk,AddHom.coe_mk,Matrix.stdBasisMatrix]
  rw [Finset.sum_eq_single a]
  · simp only [true_and,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_eq_single a']
    · simp
    · intro i _ hi
      simp [hi,Ne.symm hi]
    · simp
  · intro i _ hi
    simp [hi,Ne.symm hi]
  · simp

/-- The exact prepend operation is composition of the concrete maps,
not just a matrix operation with the same positivity property. -/
theorem choi_prepend_actual (X : Matrix (A×B) (A×B) ℂ) (Y : Matrix (B×C) (B×C) ℂ) :
    PPTChoi.choi ((mapFromChoi Y).comp (mapFromChoi X))=entryContract X Y := by
  rw [entryContract_from_Choi,choi_mapFromChoi,choi_mapFromChoi]

#print axioms choi_mapFromChoi
#print axioms choi_prepend_actual
end
end LeanSuite.PPTSlot
