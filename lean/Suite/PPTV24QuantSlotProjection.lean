import Suite.PPTV15SlotOps
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 900000
variable {I B : Type} [Fintype B] [DecidableEq I]

theorem quant_slotAct_mul (r : I) (P Q : Matrix B B ℂ) (v : Tensor I B) :
    slotAct r P (slotAct r Q v)=slotAct r (P*Q) v := by
  funext x
  have h (d : B) : slice r x (slotAct r Q v) d=(Q*ᵥslice r x v) d :=
    slotAct_slice r x Q v d
  have eq : slice r x (slotAct r Q v)=Q*ᵥslice r x v := funext h
  have a := slotAct_slice r x P (slotAct r Q v) (x r)
  have b := slotAct_slice r x (P*Q) v (x r)
  rw [Function.update_eq_self] at a b
  rw [a,b,eq,Matrix.mulVec_mulVec]

theorem quant_two_slot_projectors_exact_marks {r s : I} (rs : r≠s)
    (P Q : Matrix B B ℂ) (P2 : P*P=P) (Q2 : Q*Q=Q) (v : Tensor I B) :
    let w := slotAct s Q (slotAct r P v)
    slotAct r P w=w ∧ slotAct s Q w=w := by
  dsimp only
  constructor
  · rw [←slotAct_comm rs P Q (slotAct r P v),quant_slotAct_mul,P2]
  · rw [quant_slotAct_mul,Q2]

#print axioms quant_two_slot_projectors_exact_marks
end
end LeanSuite.PPTSlot

