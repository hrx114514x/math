import Suite.PPTV24QuantSourceFormBudget
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
set_option maxHeartbeats 1800000
variable {A P : Type} {k s : ℕ} [Fintype A] [Fintype P]
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "M" => Matrix (L×D) (L×D) ℂ

theorem quant_pairOuter_kronecker {A B : Type} (a b : A→ℂ) (x y : B→ℂ) :
    pairOuter a b⊗ₖpairOuter x y=pairOuter (prodVec a x) (prodVec b y) := by
  ext i j
  simp only [pairOuter,Matrix.kronecker_apply,Matrix.kroneckerMap_apply,prodVec,star_mul']
  ring

theorem quant_source_diagonal_L_form [DecidableEq L]
    (l : L) (v w : D→ℂ) (z : L×D→ℂ) :
    (form ((pairOuter (quantSourceBasis l) (quantSourceBasis l))⊗ₖsymmetricOuter v w) z z).re=
      (quantSourceEval z l v*star (quantSourceEval z l w)).re := by
  let b := quantSourceBasis l
  have E : pairOuter b b⊗ₖsymmetricOuter v w=
      (1/2:ℂ) • (pairOuter (prodVec b v) (prodVec b w)+pairOuter (prodVec b w) (prodVec b v)) := by
    ext i j
    simp only [Matrix.kronecker_apply,Matrix.kroneckerMap_apply,symmetricOuter,pairOuter,prodVec,Matrix.smul_apply,
      Matrix.add_apply,smul_eq_mul,star_mul']
    ring
  change (form (pairOuter b b⊗ₖsymmetricOuter v w) z z).re=_
  rw [E,LeanSuite.GlueV10.form_smulM,slotForm_add,pairOuter_form,pairOuter_form]
  change ((1/2:ℂ)*
    (slotEvaluation z (prodVec b v)*star (slotEvaluation z (prodVec b w))+
      slotEvaluation z (prodVec b w)*star (slotEvaluation z (prodVec b v)))).re=_
  have eb (a : D→ℂ) : slotEvaluation z (prodVec b a)=quantSourceEval z l a := quant_source_basis_evaluation z l a
  simp_rw [eb]
  simp only [Complex.mul_re,Complex.add_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  norm_num
  ring

theorem quant_source_cross_L_form [DecidableEq L]
    (l l' : L) (v w : D→ℂ) (z : L×D→ℂ) :
    (form ((2:ℂ)•((symmetricOuter (quantSourceBasis l) (quantSourceBasis l'))⊗ₖsymmetricOuter v w)) z z).re=
      (quantSourceEval z l v*star (quantSourceEval z l' w)).re+
      (quantSourceEval z l w*star (quantSourceEval z l' v)).re := by
  let a := quantSourceBasis l
  let b := quantSourceBasis l'
  let V := prodVec a v
  let W := prodVec a w
  let V' := prodVec b v
  let W' := prodVec b w
  have E : (2:ℂ)•((symmetricOuter a b)⊗ₖsymmetricOuter v w)=
      (1/2:ℂ) • ((pairOuter V W'+pairOuter W V')+(pairOuter V' W+pairOuter W' V)) := by
    ext i j
    simp only [Matrix.kronecker_apply,Matrix.kroneckerMap_apply,symmetricOuter,pairOuter,prodVec,Matrix.smul_apply,
      Matrix.add_apply,smul_eq_mul,star_mul',V,W,V',W']
    ring
  change (form ((2:ℂ)•((symmetricOuter a b)⊗ₖsymmetricOuter v w)) z z).re=_
  rw [E,LeanSuite.GlueV10.form_smulM]
  simp only [slotForm_add,pairOuter_form]
  change ((1/2:ℂ)*
    ((slotEvaluation z V*star (slotEvaluation z W')+slotEvaluation z W*star (slotEvaluation z V'))+
      (slotEvaluation z V'*star (slotEvaluation z W)+slotEvaluation z W'*star (slotEvaluation z V)))).re=_
  rw [show slotEvaluation z V=quantSourceEval z l v from quant_source_basis_evaluation z l v,
    show slotEvaluation z W=quantSourceEval z l w from quant_source_basis_evaluation z l w,
    show slotEvaluation z V'=quantSourceEval z l' v from quant_source_basis_evaluation z l' v,
    show slotEvaluation z W'=quantSourceEval z l' w from quant_source_basis_evaluation z l' w]
  simp only [Complex.mul_re,Complex.add_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  norm_num
  ring

def quantSourceDiagEval (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ) (l : L) : ℝ :=
  (quantSourceEval z l (quantSourceSingleVec x u (l.1,quantFirstChoice l.2))*
    star (quantSourceEval z l (quantSourceSingleVec x u (l.1,quantSecondChoice l.2)))).re

def quantSourceCrossEval (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ) (l l' : L) : ℝ :=
  let V := quantSourceDoubleVec x u (l.1,quantFirstChoice l.2) (l'.1,quantFirstChoice l'.2)
  let W := quantSourceDoubleVec x u (l.1,quantSecondChoice l.2) (l'.1,quantSecondChoice l'.2)
  (quantSourceEval z l V*star (quantSourceEval z l' W)).re+
    (quantSourceEval z l W*star (quantSourceEval z l' V)).re

theorem quant_source_L_form_exact (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ)
    (order : QuantTestAssignment P k→ℕ) :
    (form (quantSourceL x u order) z z).re=
      (∑ l : L,if l.2.1.1=((0:QuantGroup),(1:QuantGroup)) then quantSourceDiagEval x u z l else 0)+
      ∑ l : L,∑ l' : L,
        if order l.1<order l'.1 ∧ l.2.1.1=((0:QuantGroup),(1:QuantGroup)) ∧
          l'.2.1.1=((2:QuantGroup),(3:QuantGroup)) then quantSourceCrossEval x u z l l' else 0 := by
  classical
  unfold quantSourceL
  simp only [slotForm_add,slotForm_sum,Complex.add_re,Complex.re_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro l hl
    split_ifs
    · exact quant_source_diagonal_L_form l _ _ z
    · simp [form]
  · apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro l' hl'
    split_ifs
    · exact quant_source_cross_L_form l l' _ _ z
    · simp [form]

#print axioms quant_source_L_form_exact
end
end LeanSuite.PPTSlot

