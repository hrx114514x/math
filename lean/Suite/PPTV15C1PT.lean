import Suite.PPTV15C1Kernel
import Suite.PPTV15CompletionPT

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "D" => (R→A)
local notation "L" => Q × R × R × F × F

theorem tensorProductVec_real (v : R→A→ℂ) (h : ∀ r i, star (v r i)=v r i) (d : D) :
    star (tensorProductVec v d)=tensorProductVec v d := by
  simp [tensorProductVec,star_prod,h]

theorem wordReplace_real (α u : A→ℂ) (r : R)
    (ha : ∀ i, star (α i)=α i) (hu : ∀ i, star (u i)=u i) (d : D) :
    star (wordReplace α r u d)=wordReplace α r u d := by
  unfold wordReplace
  apply tensorProductVec_real
  intro s i
  by_cases e : s=r <;> simp [e,ha,hu]

theorem wordDouble_real (α u v : A→ℂ) (r s : R)
    (ha : ∀ i, star (α i)=α i) (hu : ∀ i, star (u i)=u i) (hv : ∀ i, star (v i)=v i) (d : D) :
    star (wordDouble α r s u v d)=wordDouble α r s u v d := by
  unfold wordDouble
  apply tensorProductVec_real
  intro t i
  by_cases e : t=s
  · subst t; simp [hv]
  · rw [Function.update_of_ne e]
    by_cases f : t=r <;> simp [f,ha,hu]

/-- The actual C1 test assembly, not an assumed positive replacement,
is fixed by partial transpose of the word slot for real input data. -/
theorem assembleC1_ptWord (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (ha : ∀ i, star (α i)=α i) (hu : ∀ q r j i, star (u q r j i)=u q r j i) :
    ptWord (assembleC1 α S u pick)=assembleC1 α S u pick := by
  classical
  simp only [assembleC1,ptWord_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro q' _
  by_cases h : q=q'
  · subst q'
    rw [dif_pos rfl]
    simp only [actualC1Diag,ptWord_sum,ptWord_smul]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact actualSymBlock_real_ptWord _ _ _ _
      (wordReplace_real _ _ _ ha (hu q r i)) (wordReplace_real _ _ _ ha (hu q s j))
  · rw [dif_neg h]
    simp only [actualC1Cross,ptWord_sum]
    let z := pick q q' h
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro i' _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro j' _
    exact actualSymBlock_real_ptWord _ _ _ _
      (wordDouble_real _ _ _ _ _ ha (hu q z.r i) (hu q' z.r' i'))
      (wordDouble_real _ _ _ _ _ ha (hu q z.s j) (hu q' z.s' j'))

#print axioms assembleC1_ptWord
end
end LeanSuite.PPTSlot
