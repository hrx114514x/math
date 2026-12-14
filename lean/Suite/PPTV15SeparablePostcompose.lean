import Suite.PPTV15SeparableLocalCongruence
import Suite.PPTV15ChoiAssociative

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem bob_local_congruence_block (K : Matrix C B ℂ) (X : Matrix (A×B) (A×B) ℂ)
    (i j : A×C) :
    (((1:Matrix A A ℂ) ⊗ₖ K)*X*((1:Matrix A A ℂ) ⊗ₖ K)ᴴ) i j
      = (K*(Matrix.of (fun b b' => X (i.1,b) (j.1,b')))*Kᴴ) i.2 j.2 := by
  rcases i with ⟨a,c⟩
  rcases j with ⟨a',c'⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.conjTranspose_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single a']
  · simp only [if_true,one_mul]
    apply Finset.sum_congr rfl
    intro b' _
    rw [Finset.sum_eq_single a]
    · simp
    · intro h _ hh
      simp [hh,Ne.symm hh]
    · simp
  · intro h _ hh
    simp [hh,Ne.symm hh]
  · simp

/-- Composition with an arbitrary completely positive right factor
preserves a literal product-separable Choi matrix. -/
theorem productSeparable_entryContract_right (X : Matrix (A×B) (A×B) ℂ)
    (Y : Matrix (B×C) (B×C) ℂ) (hX : productSeparable X) (hY : Y.PosSemidef) :
    productSeparable (entryContract X Y) := by
  obtain ⟨K,hK⟩ := mapFromChoi_kraus Y hY
  have eq : entryContract X Y=
      ∑ z : B×C, ((1:Matrix A A ℂ) ⊗ₖ K z)*X*((1:Matrix A A ℂ) ⊗ₖ K z)ᴴ := by
    ext i j
    let M : Matrix B B ℂ := fun b b' => X (i.1,b) (j.1,b')
    change mapFromChoi Y M i.2 j.2=_
    rw [hK,Matrix.sum_apply,Matrix.sum_apply]
    exact Finset.sum_congr rfl (fun z _ => (bob_local_congruence_block (K z) X i j).symm)
  rw [eq]
  exact productSeparable_sum_finite Finset.univ _ (fun i _ => productSeparable_localCongruences _ _ X hX)

#print axioms productSeparable_entryContract_right
end
end LeanSuite.PPTSlot
