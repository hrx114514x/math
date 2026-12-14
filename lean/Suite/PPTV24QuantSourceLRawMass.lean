import Suite.PPTV24QuantSourceLAtoms
import Suite.PPTV24QuantSourceLReindex
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (marginalL form)
noncomputable section
set_option maxHeartbeats 2400000
variable {A B P : Type} {k s : ℕ} [Fintype A] [Fintype B] [Fintype P]
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "Y" => (QuantSlot k→B)
local notation "X" => QuantTestAssignment P k
local notation "O" => Fin k×Fin s

theorem quant_source_test_eval_left_label_basis [DecidableEq X] [DecidableEq L]
    (p : X) (l : L) :
    star (quantSourceTestVector p) ⬝ᵥ quantSourceBasis l=quantSourceTestVector p l := by
  simp only [dotProduct,Pi.star_apply,quantSourceBasis,Pi.single_apply]
  rw [Finset.sum_eq_single l]
  · simp [quantSourceTestVector]
  · intro i _ ne; simp [ne]
  · simp

def quantSourceDiagSymForm (R : Matrix (D×Y) (D×Y) ℂ) (x : A→ℂ) (u : P→Fin s→A→ℂ) (l : L) : ℂ :=
  quantSymMarginalForm R (quantSourceSingleVec x u (l.1,quantFirstChoice l.2))
    (quantSourceSingleVec x u (l.1,quantSecondChoice l.2))

def quantSourceCrossSymForm (R : Matrix (D×Y) (D×Y) ℂ) (x : A→ℂ) (u : P→Fin s→A→ℂ) (l j : L) : ℂ :=
  quantSymMarginalForm R (quantSourceDoubleVec x u (l.1,quantFirstChoice l.2) (j.1,quantFirstChoice j.2))
    (quantSourceDoubleVec x u (l.1,quantSecondChoice l.2) (j.1,quantSecondChoice j.2))

noncomputable def quantSourceTestMask (p : X) : L→ℂ := by
  classical
  exact quantSourceTestVector p

theorem quant_source_L_test_mass_raw
    (R : Matrix (D×Y) (D×Y) ℂ) (x : A→ℂ) (u : P→Fin s→A→ℂ) (ord : X→ℕ) (p q : X) :
    let c := quantSourceTestMask p
    let d := quantSourceTestMask q
    quantSourceTestMass R (quantSourceL x u ord) c d=
    (∑ l : L, if l.2.1.1=((0:QuantGroup),(1:QuantGroup)) then
      quantSourceDiagSymForm R x u l * (c l*d l) else 0)+
    ∑ l : L,∑ j : L,if ord l.1<ord j.1 ∧
      l.2.1.1=((0:QuantGroup),(1:QuantGroup)) ∧ j.2.1.1=((2:QuantGroup),(3:QuantGroup)) then
      quantSourceCrossSymForm R x u l j * (c l*d j+c j*d l) else 0 := by
  classical
  dsimp only [quantSourceTestMask]
  unfold quantSourceL
  simp only [quant_source_test_mass_add,quant_source_test_mass_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    split_ifs
    · rw [quant_source_test_mass_right_symmetric,quant_source_test_eval_left_label_basis,
        quant_source_test_eval_label_basis]
      rfl
    · exact quant_source_test_mass_zero _ _ _
  · apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs
    · rw [quant_source_test_mass_both_symmetric,quant_source_test_eval_left_label_basis,
        quant_source_test_eval_label_basis,quant_source_test_eval_left_label_basis,
        quant_source_test_eval_label_basis]
      rfl
    · exact quant_source_test_mass_zero _ _ _

#print axioms quant_source_L_test_mass_raw
end
end LeanSuite.PPTSlot

