import Suite.PPTV24QuantSourceRealWords
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
variable {A P : Type} {k s : ℕ} [Fintype A] [Fintype P]
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)

def quantBothPT {I J : Type} (C : Matrix (I×J) (I×J) ℂ) : Prop :=
  ptLabel C=C ∧ ptWord C=C

theorem quantBothPT_zero {I J : Type} :
    quantBothPT (0 : Matrix (I×J) (I×J) ℂ) := ⟨rfl,rfl⟩

theorem quantBothPT_add {I J : Type} {C E : Matrix (I×J) (I×J) ℂ}
    (h : quantBothPT C) (e : quantBothPT E) : quantBothPT (C+E) := by
  exact ⟨by rw [ptLabel_add_explicit,h.1,e.1],by rw [ptWord_add,h.2,e.2]⟩

theorem quantBothPT_smul {I J : Type} (c : ℂ) {C : Matrix (I×J) (I×J) ℂ}
    (h : quantBothPT C) : quantBothPT (c•C) :=
  ⟨congrArg (fun X : Matrix (I×J) (I×J) ℂ=>c•X) h.1,
    congrArg (fun X : Matrix (I×J) (I×J) ℂ=>c•X) h.2⟩

theorem quantBothPT_sum {I J K : Type} [Fintype K] (C : K→Matrix (I×J) (I×J) ℂ)
    (h : ∀ i,quantBothPT (C i)) : quantBothPT (∑ i,C i) := by
  exact ⟨by rw [ptLabel_sum_explicit]; exact Finset.sum_congr rfl (fun i _=>(h i).1),
    by rw [ptWord_sum]; exact Finset.sum_congr rfl (fun i _=>(h i).2)⟩

theorem quant_source_basis_reality [DecidableEq L] (a b : L) :
    (quantSourceBasis a b).im=0 := by
  by_cases e : b=a <;> simp [quantSourceBasis,Pi.single_apply,e]

theorem quant_source_basis_pair_transpose [DecidableEq L] (a : L) :
    (pairOuter (quantSourceBasis a) (quantSourceBasis a))ᵀ=
    pairOuter (quantSourceBasis a) (quantSourceBasis a) := by
  ext r c
  have h (l : L) : star (quantSourceBasis a l)=quantSourceBasis a l :=
    Complex.conj_eq_iff_im.mpr (quant_source_basis_reality a l)
  simp only [Matrix.transpose_apply,pairOuter,h,mul_comm]

theorem quant_source_literal_arrays_both_PT (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (order : QuantTestAssignment P k→ℕ)
    (xr : ∀ a,star (x a)=x a) (ur : ∀ p i a,star (u p i a)=u p i a) :
    quantBothPT (quantSourceL x u order) ∧ quantBothPT (quantSourceU (k:=k) x u) ∧
    quantBothPT (quantSourceD0 (k:=k) x u) ∧ quantBothPT (quantSourceE (k:=k) x u) := by
  classical
  have rF (e : QuantSourceFilled P k s) (d : D) : (quantSourceFilledVec x u e d).im=0 :=
    Complex.conj_eq_iff_im.mp (quant_source_filled_vec_reality x u xr ur e d)
  have rS (e : QuantSourceChoice P k s) (d : D) : (quantSourceSingleVec x u e d).im=0 :=
    Complex.conj_eq_iff_im.mp (quant_source_single_vec_reality x u xr ur e d)
  have rP (e f : QuantSourceChoice P k s) (d : D) : (quantSourceDoubleVec x u e f d).im=0 :=
    Complex.conj_eq_iff_im.mp (quant_source_double_vec_reality x u xr ur e f d)
  have rE (e : QuantSourceChoice P k s) (q : QuantTestAssignment P k) (g : QuantGroup) (d : D) :
      (quantSourceDefectVec x u e q g d).im=0 :=
    Complex.conj_eq_iff_im.mp (quant_source_defect_vec_reality x u xr ur e q g d)
  have rD (l l' a : L) : ((quantSourceBasis l - quantSourceBasis l') a).im=0 := by
    simp only [Pi.sub_apply,Complex.sub_im,quant_source_basis_reality,sub_zero]
  refine ⟨?_,?_,?_,?_⟩
  · unfold quantSourceL
    apply quantBothPT_add
    · apply quantBothPT_sum
      intro l
      split_ifs
      · exact quant_kronecker_real_symmetric_pt _ _ (quant_source_basis_pair_transpose l)
          (quant_symOuter_transpose_real _ _ (rS _) (rS _))
      · exact quantBothPT_zero
    · apply quantBothPT_sum
      intro l
      apply quantBothPT_sum
      intro l'
      split_ifs
      · apply quantBothPT_smul
        exact quantL_real_dyad_bipartial _ _ _ _
          (quant_source_basis_reality l) (quant_source_basis_reality l') (rP _ _) (rP _ _)
      · exact quantBothPT_zero
  · unfold quantSourceU
    apply quantBothPT_sum
    intro e
    apply quantBothPT_sum
    intro l
    split_ifs
    · exact quantGram_real_tensor_bipartial _ _ (quant_source_basis_reality l) (rF e)
    · exact quantBothPT_zero
  · unfold quantSourceD0
    apply quantBothPT_sum
    intro e
    apply quantBothPT_sum
    intro l
    apply quantBothPT_sum
    intro l'
    split_ifs
    · exact quantGram_real_tensor_bipartial _ _ (rD l l') (rF e)
    · exact quantBothPT_zero
  · unfold quantSourceE
    apply quantBothPT_sum
    intro w
    apply quantBothPT_sum
    intro l
    apply quantBothPT_sum
    intro q
    apply quantBothPT_sum
    intro g
    split_ifs
    · exact quantGram_real_tensor_bipartial _ _ (quant_source_basis_reality l) (rE w q g)
    · exact quantBothPT_zero

#print axioms quant_source_literal_arrays_both_PT
end
end LeanSuite.PPTSlot

