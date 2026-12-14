import Suite.PPTV15EntryContract
import Suite.PPTV15CompletionCollapse

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A B Y : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => R×R×F×F
local notation "L" => Q×L₀

/-- The common-anchor identity passes through an actual next Choi
map by exact finite contraction. The residual operator is supported
on a diagonal test and supplied by the t³ regularization term. -/
theorem near_blocks_of_completion (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (P : L→Matrix D D ℂ) (b : Q→L₀→L₀→B→D→ℂ) (t r : ℂ)
    (X : Matrix (D×Y) (D×Y) ℂ) (q q' : Q) :
    collapseTest
      (entryContract (symmetricPart (assembleC1 α S u pick)+t•labelProjector P+r•realGroupedC0 b) X) q q' =
      contractLocal (pairOuter (tensorProductVec (fun _ : R => α))
        (tensorProductVec (fun _ : R => α))) X +
          t•(if q=q' then contractLocal (∑ a : L₀, P (q,a)) X else 0) := by
  rw [collapse_entryContract,collapse_completed_common_anchor α S u four hu pick,
    contractLocal_add,contractLocal_smul]
  by_cases he : q=q'
  · subst q'; simp
  · have e : contractLocal (0 : Matrix D D ℂ) X=0 := by
      ext i j
      simp [contractLocal]
    simp [he,e]

/-- Exact cancellation of the common anchor for the contrast of two
distinct tests. This is the operator before taking the Bob trace that
defines the manuscript's marginal squared seminorm of c_q-c_q'. -/
theorem near_test_contrast (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (P : L→Matrix D D ℂ) (b : Q→L₀→L₀→B→D→ℂ) (t r : ℂ)
    (X : Matrix (D×Y) (D×Y) ℂ) (q q' : Q) (h : q≠q') :
    let Z := entryContract (symmetricPart (assembleC1 α S u pick)+t•labelProjector P+r•realGroupedC0 b) X
    collapseTest Z q q+collapseTest Z q' q'-collapseTest Z q q'-collapseTest Z q' q =
      t•contractLocal (∑ a : L₀, P (q,a)) X+t•contractLocal (∑ a : L₀, P (q',a)) X := by
  dsimp only
  simp only [near_blocks_of_completion α S u four hu pick,if_true,if_pos rfl,if_neg h,
    if_neg h.symm,smul_zero,add_zero]
  abel

#print axioms near_test_contrast
end
end LeanSuite.PPTSlot
