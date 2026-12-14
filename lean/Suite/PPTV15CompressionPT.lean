import Suite.PPTV15ChoiCompression
import Suite.PPTV15C0Gram

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {A D B : Type} [Fintype A] [Fintype D] [Fintype B]
variable [DecidableEq A] [DecidableEq D] [DecidableEq B]

def firstCompression (P : Matrix D A ℂ) (X : Matrix (D×B) (D×B) ℂ) :
    Matrix (A×B) (A×B) ℂ :=
  (P ⊗ₖ (1:Matrix B B ℂ))ᴴ*X*(P ⊗ₖ (1:Matrix B B ℂ))

theorem preCongruence_choi_PSD (P : Matrix D A ℂ) :
    (PPTChoi.choi (preCongruence P)).PosSemidef := by
  let w : A×D→ℂ := fun p => star (P p.2 p.1)
  have h : PPTChoi.choi (preCongruence P)=gramRankOne w := by
    ext i j
    simp [PPTChoi.choi,preCongruence_unit,gramRankOne,w]
  rw [h]
  exact gramRankOne_pos _

theorem firstCompression_psd (P : Matrix D A ℂ) (X : Matrix (D×B) (D×B) ℂ) (hX : X.PosSemidef) :
    (firstCompression P X).PosSemidef :=
  hX.conjTranspose_mul_mul_same _

theorem firstCompression_expansion (P : Matrix D A ℂ) (X : Matrix (D×B) (D×B) ℂ) (p q : A×B) :
    firstCompression P X p q=∑ i, ∑ j, star (P i p.1)*P j q.1 * X (i,p.2) (j,q.2) := by
  rw [firstCompression,productCompression_explicit]
  simp only [entryContract,PPTChoi.choi,Matrix.of_apply,preCongruence_unit]

theorem firstCompression_ptWord (P : Matrix D A ℂ) (X : Matrix (D×B) (D×B) ℂ) :
    ptWord (firstCompression P X)=firstCompression P (ptWord X) := by
  ext p q
  simp only [ptWord,firstCompression_expansion]

theorem firstCompression_ptLabel (P : Matrix D A ℂ) (X : Matrix (D×B) (D×B) ℂ)
    (hP : ∀ i j, star (P i j)=P i j) :
    ptLabel (firstCompression P X)=firstCompression P (ptLabel X) := by
  ext p q
  simp only [ptLabel,firstCompression_expansion,hP]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms firstCompression_ptWord
#print axioms firstCompression_ptLabel
end
end LeanSuite.PPTSlot
