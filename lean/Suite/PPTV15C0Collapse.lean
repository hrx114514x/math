import Suite.PPTV15GroupedGram

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q L D : Type} [Fintype Q] [Fintype L] [Fintype D] [DecidableEq Q] [DecidableEq L]
local notation "W" => D→ℂ
local notation "Z" => ((Q×L)×D)→ℂ

def repeatAlongLabels (u : Q→W) : Z := fun i => u i.1.1 i.2

theorem c0_annihilates_test_anchor (K : Q→L→Submodule ℂ W) (u : Q→W) :
    groupedGram K*ᵥrepeatAlongLabels u=0 := by
  apply (groupedGram_kernel_iff K _).mpr
  intro q
  apply (overlapGram_kernel_iff (K q) _).mpr
  intro a b x hx
  rfl

/-- Exact vanishing of C0 after summing the source's e_{qp} along both
test blocks, expressed as a quadratic form of the natural inclusion.
This is stronger than the test-testing diagonal identity: C0 kills
each block-constant lift before the form is taken. -/
theorem c0_test_block_sum_zero (K : Q→L→Submodule ℂ W) (u v : Q→W) :
    LeanSuite.GlueV10.form (groupedGram K) (repeatAlongLabels u) (repeatAlongLabels v)=0 := by
  rw [LeanSuite.GlueV10.form,c0_annihilates_test_anchor K v,dotProduct_zero]

#print axioms c0_test_block_sum_zero
end
end LeanSuite.PPTSlot
