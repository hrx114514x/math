import Suite.PPTV15EntryContract
import Suite.GlueV11Place
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (tensorVec)
noncomputable section
variable {L D Y : Type} [Fintype L] [Fintype D] [Fintype Y] [DecidableEq L]

theorem quant_entryContract_zero_from_row_support
    (C : Matrix (L×D) (L×D) ℂ) (X : Matrix (D×Y) (D×Y) ℂ) (l : L) (y : Y→ℂ)
    (h : ∀ p : L×D, X*ᵥtensorVec (fun d=>C p (l,d)) y=0) :
    entryContract C X*ᵥtensorVec (Pi.single l (1:ℂ)) y=0 := by
  funext p
  simp only [Matrix.mulVec,dotProduct,tensorVec,Fintype.sum_prod_type,Pi.single_apply,ite_mul,
    one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [entryContract,Matrix.of_apply,Finset.sum_mul,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,Pi.zero_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  rw [Finset.sum_comm]
  have q := congrFun (h (p.1,d)) (d,p.2)
  simp only [Matrix.mulVec,dotProduct,tensorVec,Fintype.sum_prod_type,Pi.zero_apply] at q
  apply Eq.trans _ q
  apply Finset.sum_congr rfl
  intro d' _
  apply Finset.sum_congr rfl
  intro y' _
  ring

#print axioms quant_entryContract_zero_from_row_support
end
end LeanSuite.PPTSlot
