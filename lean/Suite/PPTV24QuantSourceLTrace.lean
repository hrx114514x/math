import Suite.PPTV24QuantSourceTraceScalar
import Suite.PPTV24QuantSourceLReindex
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (marginalL form)
noncomputable section
set_option maxHeartbeats 1800000
variable {A B P : Type} {k s : ℕ} [Fintype A] [Fintype B] [Fintype P]
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "X" => QuantTestAssignment P k
local notation "Y" => (QuantSlot k→B)
local notation "O" => (Fin k×Fin s)

theorem quant_source_basis_orthogonality [DecidableEq L] (l l' : L) :
    star (quantSourceBasis l') ⬝ᵥ quantSourceBasis l=if l=l' then 1 else 0 := by
  simp only [dotProduct,Pi.star_apply,quantSourceBasis,Pi.single_apply]
  rw [Finset.sum_eq_single l']
  · by_cases e : l=l'
    · simp [e]
    · simp [e,Ne.symm e]
  · intro i _ ni; simp [ni]
  · simp

theorem quant_source_literal_L_trace_diagonal_only
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (ord : X→ℕ)
    (R : Matrix (D×Y) (D×Y) ℂ) :
    (entryContract (quantSourceL x u ord) R).trace=
    ∑ l : L, if l.2.1.1=((0:QuantGroup),(1:QuantGroup)) then
      (form (marginalL R)
          (star (quantSourceSingleVec x u (l.1,quantFirstChoice l.2)))
          (star (quantSourceSingleVec x u (l.1,quantSecondChoice l.2)))+
        form (marginalL R)
          (star (quantSourceSingleVec x u (l.1,quantSecondChoice l.2)))
          (star (quantSourceSingleVec x u (l.1,quantFirstChoice l.2))))/2 else 0 := by
  classical
  unfold quantSourceL
  simp only [quant_source_entryContract_add_left,Matrix.trace_add,quant_source_trace_linear_sum]
  have E : (∑ l : L,∑ j : L,
      (entryContract
        (if ord l.1<ord j.1 ∧ l.2.1.1=((0:QuantGroup),(1:QuantGroup)) ∧
          j.2.1.1=((2:QuantGroup),(3:QuantGroup)) then
          (2:ℂ) • ((symmetricOuter (quantSourceBasis l) (quantSourceBasis j)) ⊗ₖ
            (symmetricOuter (quantSourceDoubleVec x u (l.1,quantFirstChoice l.2) (j.1,quantFirstChoice j.2))
              (quantSourceDoubleVec x u (l.1,quantSecondChoice l.2) (j.1,quantSecondChoice j.2))))
        else 0) R).trace)=0 := by
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with h
    · have ne : l≠j := fun e=>h.1.ne (congrArg (fun a : L=>ord a.1) e)
      rw [entryContract_smul_left_actual,Matrix.trace_smul,
        quant_source_entryContract_symmetric_left_trace_zero _ _ _ _ R
          (by rw [quant_source_basis_orthogonality,if_neg ne])
          (by rw [quant_source_basis_orthogonality,if_neg ne.symm]),smul_zero]
    · simp [entryContract,Matrix.trace,Matrix.diag_apply]
  rw [E,add_zero]
  apply Finset.sum_congr rfl
  intro l _
  split_ifs
  · rw [quant_source_entryContract_tensor_symmetric_trace,quant_source_basis_orthogonality,if_pos rfl,mul_one]
  · simp [entryContract,Matrix.trace,Matrix.diag_apply]

#print axioms quant_source_literal_L_trace_diagonal_only
end
end LeanSuite.PPTSlot

