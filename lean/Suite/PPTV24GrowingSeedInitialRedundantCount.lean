import Suite.PPTV24GrowingSeedLabels
namespace LeanSuite.PPTSlot
noncomputable section

theorem seed_initial_redundant_count (q : ℕ) :
    q*(Fintype.card (Fin (2*q+3))-1)+3≤Fintype.card (Sym2 (Fin (2*q+3))) := by
  rw [seedSourceLabel_card,Fintype.card_fin]
  rw [Nat.le_div_iff_mul_le (by decide : 0<(2:ℕ))]
  have E : (2*q+3)-1=2*q+2 := by omega
  rw [E]
  nlinarith

#print axioms seed_initial_redundant_count
end
end LeanSuite.PPTSlot
