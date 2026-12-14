import Suite.PPTV24QuantSourceArrays
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {A P : Type} {k s : ℕ} [Fintype A] [Fintype P]

theorem quant_source_pairOuter_conjTranspose {I : Type} (v w : I→ℂ) :
    (pairOuter v w)ᴴ=pairOuter w v := by
  ext i j
  simp only [Matrix.conjTranspose_apply,pairOuter,star_mul',star_star,mul_comm]

theorem quant_source_symmetricOuter_isHermitian {I : Type} (v w : I→ℂ) :
    (symmetricOuter v w).IsHermitian := by
  change (symmetricOuter v w)ᴴ=symmetricOuter v w
  unfold symmetricOuter
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
    quant_source_pairOuter_conjTranspose]
  rw [add_comm (pairOuter w v), show star (1/2:ℂ)=(1/2:ℂ) by simp]

theorem quant_source_hermitian_kronecker {I J : Type} {H : Matrix I I ℂ} {K : Matrix J J ℂ}
    (h : H.IsHermitian) (e : K.IsHermitian) : (H⊗ₖK).IsHermitian := by
  change (H⊗ₖK)ᴴ=H⊗ₖK
  ext a b
  have h' := congrFun (congrFun h a.1) b.1
  have e' := congrFun (congrFun e a.2) b.2
  simp only [Matrix.conjTranspose_apply] at h' e'
  simp only [Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.kroneckerMap_apply,star_mul',h',e']

theorem quant_source_hermitian_sum {I J : Type} (S : Finset I) (F : I→Matrix J J ℂ)
    (h : ∀ i∈S,(F i).IsHermitian) : (∑ i∈S,F i).IsHermitian := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S ni ih =>
    rw [Finset.sum_insert ni]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

theorem quant_source_L_isHermitian (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (ord : QuantTestAssignment P k→ℕ) : (quantSourceL x u ord).IsHermitian := by
  classical
  unfold quantSourceL
  apply Matrix.IsHermitian.add
  · apply quant_source_hermitian_sum
    intro l _
    split_ifs
    · apply quant_source_hermitian_kronecker
      · exact quant_source_pairOuter_conjTranspose _ _
      · exact quant_source_symmetricOuter_isHermitian _ _
    · exact Matrix.isHermitian_zero
  · apply quant_source_hermitian_sum
    intro l _
    apply quant_source_hermitian_sum
    intro j _
    split_ifs
    · rename_i h
      have h₀ := quant_source_hermitian_kronecker
        (quant_source_symmetricOuter_isHermitian (quantSourceBasis l) (quantSourceBasis j))
        (quant_source_symmetricOuter_isHermitian
          (quantSourceDoubleVec x u (l.1,quantFirstChoice l.2) (j.1,quantFirstChoice j.2))
          (quantSourceDoubleVec x u (l.1,quantSecondChoice l.2) (j.1,quantSecondChoice j.2)))
      change (2 • _)ᴴ=2 • _
      rw [Matrix.conjTranspose_smul,h₀]
      simp
    · exact Matrix.isHermitian_zero

#print axioms quant_source_L_isHermitian
end
end LeanSuite.PPTSlot

