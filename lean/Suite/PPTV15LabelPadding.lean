import Suite.PPTV15FullLabelSpaces

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "W" => (R→A)→ℂ
local notation "L" => Q×R×R×F×F

theorem wordReplace_zero (α : A→ℂ) (r : R) : wordReplace α r 0=0 := by
  funext x
  unfold wordReplace tensorProductVec
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)

theorem wordDouble_zero_fst (α : A→ℂ) (r s : R) (h : r≠s) (v : A→ℂ) :
    wordDouble α r s 0 v=0 := by
  funext x
  unfold wordDouble tensorProductVec
  apply Finset.prod_eq_zero (Finset.mem_univ r)
  simp [Function.update_of_ne h]

theorem wordDouble_zero_snd (α : A→ℂ) (r s : R) (u : A→ℂ) :
    wordDouble α r s u 0=0 := by
  funext x
  unfold wordDouble tensorProductVec
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp)

theorem markedLine_zero (α : A→ℂ) (r : R) : markedLine α r 0=⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  rintro w (h|⟨s,b,ne,rfl⟩)
  · have e : w=wordReplace α r 0 := h
    rw [e,wordReplace_zero]
    exact Submodule.zero_mem _
  · rw [wordDouble_zero_fst _ _ _ ne]
    exact Submodule.zero_mem _

def completeMark (J : Q→R→Finset F) (hn : ∀ q r, (J q r).Nonempty)
    (q : Q) (r : R) (i : F) : F :=
  if i∈J q r then i else Classical.choose (hn q r)

theorem completeMark_mem (J : Q→R→Finset F) (hn : ∀ q r, (J q r).Nonempty)
    (q : Q) (r : R) (i : F) : completeMark J hn q r i∈J q r := by
  unfold completeMark
  split_ifs with h
  · exact h
  · exact Classical.choose_spec (hn q r)

def completeLabel (J : Q→R→Finset F) (hn : ∀ q r, (J q r).Nonempty) (p : L) : L :=
  (p.1,p.2.1,p.2.2.1,completeMark J hn p.1 p.2.1 p.2.2.2.1,
    completeMark J hn p.1 p.2.2.1 p.2.2.2.2)

/-- Zero padding does not create a new marked vector direction.
An invalid index can be replaced by an existing valid index whenever
we need to extend its overlap functional. -/
theorem paddedLabel_le_completedLabel (α : A→ℂ) (S : Q→Finset R)
    (u : Q→R→F→A→ℂ) (J : Q→R→Finset F) (hn : ∀ q r, (J q r).Nonempty)
    (hz : ∀ q r j, j∉J q r → u q r j=0) (p : L) :
    actualTestSpace α S u p ≤ actualTestSpace α S u (completeLabel J hn p) := by
  rcases p with ⟨q,r,s,i,j⟩
  have m (r : R) (i : F) :
      markedLine α r (u q r i)≤markedLine α r (u q r (completeMark J hn q r i)) := by
    by_cases e : i∈J q r
    · simp [completeMark,e]
    · rw [hz q r i e,markedLine_zero]
      exact bot_le
  unfold completeLabel actualTestSpace
  split_ifs
  · exact sup_le_sup (m r i) (m s j)
  · exact le_rfl

#print axioms paddedLabel_le_completedLabel
end
end LeanSuite.PPTSlot
