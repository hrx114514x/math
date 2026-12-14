import Suite.PPTV24QuantBoundedRealPack
import Suite.PPTV24QuantGrowthChannelTransfer

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
local notation "J" => PPTChoi.choi

theorem quant_growing_forward_data_from_bounded_real_chain {m : ℕ} {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {X : Matrix (A×B) (A×B) ℂ}
    (h : BoundedRealPPTChain (quantGrowthBase^((1+7*m)*256^m:ℕ)) (m+1) A B X)
    (hn : ¬productSeparable X) : Nonempty (QuantGrowingForwardData m) := by
  obtain ⟨S⟩:=quant_bounded_real_chain_indexed h hn
  let H := S.H
  letI := S.instF
  letI := S.instD
  let Ch : ForwardChoi H := fun i j=>J (S.F i j)
  have zeroCh (i j) (h : j.val≠i.val+1) : Ch i j=0 := by
    dsimp [Ch]
    rw [S.support i j h,choi_linear_zero]
  have mapEq : (fun i j=>mapFromChoi (Ch i j))=S.F := by
    funext i j
    apply choi_injective_actual
    rw [choi_mapFromChoi]
  have no : ¬productSeparable (J (dependentBlockPow H (fun i j=>mapFromChoi (Ch i j))
      m 0 (Fin.last (m+1)))) := by
    have P := S.power
    simp only [Nat.add_sub_cancel] at P
    rw [mapEq,P,relabelChoi_productSeparable_iff]
    exact hn
  exact ⟨⟨H,S.inhabited_blocks,S.size,Ch,S.cert,zeroCh,S.nonzero,no⟩⟩

#print axioms quant_growing_forward_data_from_bounded_real_chain
end
end LeanSuite.PPTSlot
