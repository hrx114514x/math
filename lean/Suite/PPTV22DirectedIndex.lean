import Suite.PPTV22Corner
import Suite.PPTV22BlockSeparable

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {m : ℕ}
variable (H : Fin (m+2)→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "Maps" => DependentBlockMaps H
local notation "J" => PPTChoi.choi

/-- The precise positive-power threshold, once the actual normalized
forward links are installed. Zero-based n denotes the power n+1. -/
theorem directed_block_EB_endpoint (G : Maps)
    (hp : ∀ i j, (J (G i j)).PosSemidef)
    (he : ∀ i j : Fin (m+2), j.val≠i.val+1 → productSeparable (J (G i j)))
    (hn : ¬productSeparable (J (dependentBlockPow H G m 0 (Fin.last (m+1))))) :
    ¬productSeparable (J (iterPositive (assembledBlockLinearMap H G) m)) ∧
      productSeparable (J (iterPositive (assembledBlockLinearMap H G) (m+1))) := by
  simp only [assembled_positive_power]
  constructor
  · intro h
    exact hn (assembled_choi_separable_blocks H _ h 0 (Fin.last (m+1)))
  · apply assembled_choi_separable_of_blocks
    intro i j
    apply dependentBlockPow_separable_off_distance H G hp he (m+1) i j
    have jl := j.isLt
    omega

#print axioms directed_block_EB_endpoint
end
end LeanSuite.PPTSlot
