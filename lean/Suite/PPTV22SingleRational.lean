import Suite.PPTV22RawRationalCompletion
import Suite.PPTV22IndexConstruction

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
local notation "J" => PPTChoi.choi

/-- All positive target lengths. This is the actual single bistochastic
PPT channel with the sharp two adjacent powers, not merely a chain. -/
theorem arbitrarily_large_exact_rational_PPT_index (m : ℕ) :
    ∃ K : Type, ∃ f : Fintype K, ∃ d : DecidableEq K,
    ∃ G : Matrix K K ℂ →ₗ[ℂ] Matrix K K ℂ,
    G 1=1 ∧ (∀ Z, (G Z).trace=Z.trace) ∧ (J G).PosSemidef ∧
    ptWord (J G)=J G ∧ ptLabel (J G)=J G ∧ EntryRat (J G) ∧
    ¬productSeparable (J (iterPositive G m)) ∧ productSeparable (J (iterPositive G (m+1))) := by
  obtain ⟨A,B,fA,fB,dA,dB,X,hX,hn⟩ := arbitrarily_long_rational_PPT_composition m
  letI := fA
  letI := fB
  letI := dA
  letI := dB
  obtain ⟨S⟩ := nonseparable_chain_indexed hX hn
  let H := S.H
  letI := S.instF
  letI := S.instD
  let Ch : ForwardChoi H := fun i j => J (S.F i j)
  have zeroCh (i j) (h : j.val≠i.val+1) : Ch i j=0 := by
    dsimp [Ch]
    rw [S.support i j h,choi_linear_zero]
  have mapEq : (fun i j => mapFromChoi (Ch i j))=S.F := by
    funext i j
    apply choi_injective_actual
    rw [choi_mapFromChoi]
  have nsep : ¬productSeparable (J (dependentBlockPow H (fun i j => mapFromChoi (Ch i j))
      m 0 (Fin.last (m+1)))) := by
    have P := S.power
    simp only [Nat.add_sub_cancel] at P
    rw [mapEq,P,relabelChoi_productSeparable_iff]
    exact hn
  obtain ⟨G,hG⟩ := rational_directed_completion_from_raw_links H Ch S.inhabited_blocks S.cert zeroCh S.nonzero nsep
  exact ⟨_,inferInstance,inferInstance,G,hG⟩

#print axioms arbitrarily_large_exact_rational_PPT_index
end
end LeanSuite.PPTSlot
