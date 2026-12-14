import Suite.PPTV15BlockCollapse
import Suite.PPTV15C1Kernel

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]

theorem collapseC1_diagonal (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (q q' q₀ : Q) :
    collapseTest (actualC1Diag α S u q₀) q q' =
      if q=q₀ ∧ q'=q₀ then
        pairOuter (tensorProductVec (fun _ : R => α)) (tensorProductVec (fun _ : R => α)) else 0 := by
  simp only [actualC1Diag,collapseTest_sum,collapseTest_smul,collapseTest_actualSymBlock]
  by_cases e : q=q₀ ∧ q'=q₀
  · simp only [if_pos e]
    exact diagonal_test_block_realizes_anchor (S q₀) (four q₀) α (u q₀) (hu q₀)
  · simp [e]

theorem collapseC1_cross (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (q q' q₀ q₁ : Q) (p : ChosenSlots S q₀ q₁) :
    collapseTest (actualC1Cross α u q₀ q₁ p.r p.s p.r' p.s') q q' =
      if q=q₀ ∧ q'=q₁ then
        pairOuter (tensorProductVec (fun _ : R => α)) (tensorProductVec (fun _ : R => α)) else 0 := by
  simp only [actualC1Cross,collapseTest_sum,collapseTest_actualSymBlock]
  by_cases e : q=q₀ ∧ q'=q₁
  · simp only [if_pos e]
    have h := cross_test_block_realizes_anchor α _ _ _ _ p.hrr p.hss _ _ _ _
      (hu q₀ p.r p.hr) (hu q₀ p.s p.hs) (hu q₁ p.r' p.hr') (hu q₁ p.s' p.hs')
    simpa only [Fintype.sum_prod_type] using h
  · simp [e]

/-- Every actual test block of the source C1 sums to the common
rank-one projector, with no hypothesis about cross-test compatibility. -/
theorem collapseC1_common_anchor (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q') (q q' : Q) :
    collapseTest (assembleC1 α S u pick) q q' =
      pairOuter (tensorProductVec (fun _ : R => α)) (tensorProductVec (fun _ : R => α)) := by
  let X := pairOuter (tensorProductVec (fun _ : R => α)) (tensorProductVec (fun _ : R => α))
  unfold assembleC1
  simp only [collapseTest_sum]
  have e (a b : Q) : collapseTest
      (if h : a=b then actualC1Diag α S u a else
        let p := pick a b h
        actualC1Cross α u a b p.r p.s p.r' p.s') q q' =
      if q=a ∧ q'=b then X else 0 := by
    by_cases h : a=b
    · subst b
      rw [dif_pos rfl]
      exact collapseC1_diagonal α S u four hu q q' a
    · rw [dif_neg h]
      exact collapseC1_cross α S u hu q q' a b (pick a b h)
  simp_rw [e]
  rw [Finset.sum_eq_single q]
  · simp [X]
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

#print axioms collapseC1_common_anchor
end
end LeanSuite.PPTSlot
