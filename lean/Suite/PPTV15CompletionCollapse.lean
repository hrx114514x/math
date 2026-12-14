import Suite.PPTV15C1Collapse
import Suite.PPTV15TruePPTCompletion
import Suite.PPTV15C0Collapse

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section

section generic
variable {Q L D B : Type} [Fintype Q] [Fintype L] [Fintype D] [Fintype B]
variable [DecidableEq Q] [DecidableEq L]
local notation "W" => D→ℂ
local notation "M" => Matrix ((Q×L)×D) ((Q×L)×D) ℂ

theorem collapseTest_conjTranspose (X : M) (q q' : Q) :
    collapseTest Xᴴ q q'=(collapseTest X q' q)ᴴ := by
  ext i j
  simp only [collapseTest,Matrix.of_apply,Matrix.conjTranspose_apply,star_sum]
  exact Finset.sum_comm

theorem collapseTest_placeDiff (q q₀ : Q) (a a' : L) (u : W) (i : D) :
    (∑ j : L, overlapDifference (q₀,a) (q₀,a') u ((q,j),i))=0 := by
  change (∑ j : L, (placeLabel (q₀,a) u-placeLabel (q₀,a') u) ((q,j),i))=0
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,collapseTest_place_label,sub_self]

theorem collapseTest_gramDiff_zero (q q' q₀ : Q) (a a' : L) (u : W) :
    collapseTest (gramRankOne (overlapDifference (q₀,a) (q₀,a') u)) q q'=0 := by
  ext i j
  simp only [collapseTest,Matrix.of_apply,gramRankOne,Matrix.zero_apply]
  have he (a₀ : L) :
      (∑ b : L, overlapDifference (q₀,a) (q₀,a') u ((q,a₀),i) *
        star (overlapDifference (q₀,a) (q₀,a') u ((q',b),j)))=0 := by
    rw [← Finset.mul_sum,← star_sum,collapseTest_placeDiff,star_zero,mul_zero]
  simp only [he,Finset.sum_const_zero]

theorem collapseTest_realC0_zero (b : Q→L→L→B→W) (q q' : Q) :
    collapseTest (realGroupedC0 b) q q'=0 := by
  simp only [realGroupedC0,gramFamily,collapseTest_sum]
  have h (p : Q×L×L×B) : collapseTest
      (gramRankOne (overlapDifference (p.1,p.2.1) (p.1,p.2.2.1) (b p.1 p.2.1 p.2.2.1 p.2.2.2)))
      q q'=0 := collapseTest_gramDiff_zero q q' _ _ _ _
  simp only [h,Finset.sum_const_zero]

theorem collapseTest_labelProjector (X : Q×L→Matrix D D ℂ) (q q' : Q) :
    collapseTest (labelProjector X) q q'=if q=q' then ∑ a : L, X (q,a) else 0 := by
  classical
  ext i j
  simp only [collapseTest,labelProjector,Matrix.of_apply]
  by_cases e : q=q'
  · subst q'
    simp only [if_true,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ nb
      simp [Ne.symm nb]
    · simp
  · simp [e]
end generic

variable {Q R F A B : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => R×R×F×F
local notation "L" => Q×L₀

theorem collapseTest_symmetricC1 (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q') (q q' : Q) :
    collapseTest (symmetricPart (assembleC1 α S u pick)) q q' =
      pairOuter (tensorProductVec (fun _ : R => α)) (tensorProductVec (fun _ : R => α)) := by
  rw [symmetricPart,collapseTest_smul,collapseTest_add,collapseTest_conjTranspose,
    collapseC1_common_anchor α S u four hu pick q q',
    collapseC1_common_anchor α S u four hu pick q' q,pairOuter_conjTranspose]
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
  ring

/-- Exact common-anchor identity of the full PPT completion:
every cross-test collapse gives the same anchor projector and each
diagonal test adds precisely t³ times the sum of its local projectors. -/
theorem collapse_completed_common_anchor (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (P : L→Matrix D D ℂ) (b : Q→L₀→L₀→B→D→ℂ) (t r : ℂ) (q q' : Q) :
    collapseTest (symmetricPart (assembleC1 α S u pick) + t•labelProjector P + r•realGroupedC0 b) q q' =
      pairOuter (tensorProductVec (fun _ : R => α)) (tensorProductVec (fun _ : R => α)) +
        t•(if q=q' then ∑ a : L₀, P (q,a) else 0) := by
  simp only [collapseTest_add,collapseTest_smul,collapseTest_realC0_zero,smul_zero,add_zero,
    collapseTest_symmetricC1 α S u four hu pick,collapseTest_labelProjector]

#print axioms collapse_completed_common_anchor
end
end LeanSuite.PPTSlot
