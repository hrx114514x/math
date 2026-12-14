import Suite.PPTV15PaddedAgreement
import Suite.PPTV15C1Kernel

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "D" => (R→A)
local notation "L" => Q×R×R×F×F
local notation "Z" => L×D→ℂ
local notation "M" => Matrix (L×D) (L×D) ℂ
local notation "form" => LeanSuite.GlueV10.form

def LabelMatrixSupport (J : Q→R→Finset F) (X : M) : Prop :=
  ∀ a b : L×D, (¬allowedMarkLabel J a.1 ∨ ¬allowedMarkLabel J b.1) → X a b=0

theorem labelSupport_sum {I : Type} (J : Q→R→Finset F) (s : Finset I) (X : I→M)
    (hx : ∀ i∈s, LabelMatrixSupport J (X i)) : LabelMatrixSupport J (∑ i∈s,X i) := by
  intro a b h
  simp only [Matrix.sum_apply]
  exact Finset.sum_eq_zero (fun i hi => hx i hi a b h)

theorem labelSupport_smul (J : Q→R→Finset F) (X : M) (hx : LabelMatrixSupport J X) (r : ℂ) :
    LabelMatrixSupport J (r•X) := by
  intro a b h
  simp [hx a b h]

theorem labelSupport_symBlock (J : Q→R→Finset F) (p p' : L) (x y : D→ℂ)
    (h : (¬allowedMarkLabel J p ∨ ¬allowedMarkLabel J p') → x=0 ∨ y=0) :
    LabelMatrixSupport J (actualSymBlock p p' x y) := by
  intro a b hn
  by_cases ea : a.1=p <;> by_cases eb : b.1=p'
  · have h' : ¬allowedMarkLabel J p ∨ ¬allowedMarkLabel J p' := by
      simpa [ea,eb] using hn
    rcases h h' with hx|hy
    · simp [actualSymBlock,placeLabel,pairOuter,ea,eb,hx]
    · simp [actualSymBlock,placeLabel,pairOuter,ea,eb,hy]
  · simp [actualSymBlock,placeLabel,pairOuter,ea,eb]
  · simp [actualSymBlock,placeLabel,pairOuter,ea,eb]
  · simp [actualSymBlock,placeLabel,pairOuter,ea,eb]

/-- Actual C1 has zero outside the paper's genuine variable label
sets when each omitted summand is padded with zero. -/
theorem assembleC1_variable_label_support (α : A→ℂ) (S : Q→Finset R)
    (u : Q→R→F→A→ℂ) (J : Q→R→Finset F) (hz : ∀ q r j, j∉J q r → u q r j=0)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q') :
    LabelMatrixSupport J (assembleC1 α S u pick) := by
  classical
  unfold assembleC1
  apply labelSupport_sum
  intro q _
  apply labelSupport_sum
  intro q' _
  by_cases e : q=q'
  · subst q'
    rw [dif_pos rfl]
    unfold actualC1Diag
    apply labelSupport_sum
    intro r _
    apply labelSupport_sum
    intro s _
    apply labelSupport_smul
    apply labelSupport_sum
    intro i _
    apply labelSupport_sum
    intro j _
    apply labelSupport_symBlock
    intro he
    have h : ¬(i∈J q r ∧ j∈J q s) := by
      simpa only [allowedMarkLabel,or_self] using he
    push_neg at h
    by_cases hi : i∈J q r
    · right
      rw [hz q s j (h hi),wordReplace_zero]
    · left
      rw [hz q r i hi,wordReplace_zero]
  · rw [dif_neg e]
    let p := pick q q' e
    change LabelMatrixSupport J (actualC1Cross α u q q' p.r p.s p.r' p.s')
    unfold actualC1Cross
    apply labelSupport_sum
    intro i _
    apply labelSupport_sum
    intro i' _
    apply labelSupport_sum
    intro j _
    apply labelSupport_sum
    intro j' _
    apply labelSupport_symBlock
    intro he
    rcases he with he|he
    · change ¬(i∈J q p.r ∧ j∈J q p.s) at he
      push_neg at he
      by_cases h : i∈J q p.r
      · right
        rw [hz q p.s j (he h),wordDouble_zero_fst _ _ _ p.hss]
      · left
        rw [hz q p.r i h,wordDouble_zero_fst _ _ _ p.hrr]
    · change ¬(i'∈J q' p.r' ∧ j'∈J q' p.s') at he
      push_neg at he
      by_cases h : i'∈J q' p.r'
      · right
        rw [hz q' p.s' j' (he h),wordDouble_zero_snd]
      · left
        rw [hz q' p.r' i' h,wordDouble_zero_snd]

theorem supported_form_same_on_valid (J : Q→R→Finset F) (X : M)
    (hX : LabelMatrixSupport J X) (z z' : Z)
    (hz : ∀ p : L×D, allowedMarkLabel J p.1 → z p=z' p) :
    form X z z=form X z' z' := by
  classical
  simp only [LeanSuite.GlueV10.form,dotProduct,Matrix.mulVec,Pi.star_apply]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  by_cases ho : allowedMarkLabel J p.1 <;> by_cases hq : allowedMarkLabel J q.1
  · rw [hz p ho,hz q hq]
  · rw [hX p q (Or.inr hq)]; simp
  · rw [hX p q (Or.inl ho)]; simp
  · rw [hX p q (Or.inl ho)]; simp

/-- Genuine variable-label C1 kernel positivity, with the exact
omitted-label support and an explicit harmless extension of test
functionals to the uniform algebraic proof. -/
theorem variableLabel_C1_positive (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (four : ∀ q, (S q).card=4) (hu : ∀ q r, r∈S q → ∑ i, u q r i=α)
    (J : Q→R→Finset F) (hn : ∀ q r, (J q r).Nonempty) (hz : ∀ q r j, j∉J q r → u q r j=0)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (refs : Q→R) (hrefs : ∀ q, refs q∈S q) (k : F) (z : Z)
    (h : WithinTestAgreement (restrictLabelSpaces J (actualTestSpace α S u)) z) :
    0 ≤ form (assembleC1 α S u pick) z z := by
  have e := variable_label_agreement_extends α S u J hn hz z h
  rw [supported_form_same_on_valid J _ (assembleC1_variable_label_support α S u J hz pick) z
    (extendPaddedState J hn z)]
  · exact assembleC1_positive_on_kernel α S u four hu pick refs hrefs k _ e
  · intro p hp
    change z p=z (completeLabel J hn p.1,p.2)
    rw [completeLabel_eq_of_valid J hn _ hp]

#print axioms assembleC1_variable_label_support
#print axioms variableLabel_C1_positive
end
end LeanSuite.PPTSlot
