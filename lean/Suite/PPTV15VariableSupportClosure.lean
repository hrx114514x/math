import Suite.PPTV15VariablePPTCompletion
import Suite.PPTV15EntryContract

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A B Y : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A] [Fintype B]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L₀" => R×R×F×F
local notation "L" => Q×L₀
local notation "M" => Matrix (L×D) (L×D) ℂ

theorem labelSupport_add (J : Q→R→Finset F) (A B : M)
    (hA : LabelMatrixSupport J A) (hB : LabelMatrixSupport J B) :
    LabelMatrixSupport J (A+B) := by intro i j h; simp [hA i j h,hB i j h]

theorem restricted_projector_labelSupport (J : Q→R→Finset F) (P : L→Matrix D D ℂ) :
    LabelMatrixSupport J (labelProjector (restrictLocalProjectors J P)) := by
  classical
  rintro ⟨a,i⟩ ⟨b,j⟩ n
  by_cases e : a=b
  · subst b
    obtain n|n := n <;> simp [labelProjector,restrictLocalProjectors,n]
  · simp [labelProjector,e]

theorem restricted_C0_labelSupport (J : Q→R→Finset F) (G : L→Submodule ℂ (D→ℂ))
    (b : Q→L₀→L₀→B→D→ℂ)
    (h : ∀ q p p' i, b q p p' i∈restrictLabelSpaces J G (q,p) ⊓ restrictLabelSpaces J G (q,p')) :
    LabelMatrixSupport J (realGroupedC0 b) := by
  classical
  unfold realGroupedC0 gramFamily
  apply labelSupport_sum
  rintro ⟨q,p,p',i⟩ _ a a' hn
  have e (a : L×D) (ha : ¬allowedMarkLabel J a.1) :
      overlapDifference (q,p) (q,p') (b q p p' i) a=0 := by
    unfold overlapDifference
    by_cases h1 : a.1=(q,p)
    · have h0 : b q p p' i=0 := by
        have g := (h q p p' i).1
        rw [restrictLabelSpaces,if_neg (by simpa [h1] using ha)] at g
        exact g
      simp [h0]
    · by_cases h2 : a.1=(q,p')
      · have h0 : b q p p' i=0 := by
          have g := (h q p p' i).2
          rw [restrictLabelSpaces,if_neg (by simpa [h2] using ha)] at g
          exact g
        simp [h0]
      · simp [h1,h2]
  rcases hn with hn|hn
  · simp [gramRankOne,e a hn]
  · simp [gramRankOne,e a' hn]

theorem variableCompletion_labelSupport (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ)
    (J : Q→R→Finset F) (hz : ∀ q r i, i∉J q r → u q r i=0)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q') (P : L→Matrix D D ℂ)
    (G : L→Submodule ℂ (D→ℂ)) (b : Q→L₀→L₀→B→D→ℂ)
    (h : ∀ q p p' i, b q p p' i∈restrictLabelSpaces J G (q,p)⊓restrictLabelSpaces J G (q,p'))
    (t r : ℂ) :
    LabelMatrixSupport J (symmetricPart (assembleC1 α S u pick) +
      t•labelProjector (restrictLocalProjectors J P)+r•realGroupedC0 b) :=
  labelSupport_add J _ _
    (labelSupport_add J _ _
      (labelSupport_symmetricPart J _ (assembleC1_variable_label_support α S u J hz pick))
      (labelSupport_smul J _ (restricted_projector_labelSupport J P) t))
    (labelSupport_smul J _ (restricted_C0_labelSupport J G b h) r)

theorem entryContract_preserves_labelSupport (J : Q→R→Finset F) (C : M)
    (hC : LabelMatrixSupport J C) (X : Matrix (D×Y) (D×Y) ℂ) (p p' : L×Y)
    (h : ¬allowedMarkLabel J p.1 ∨ ¬allowedMarkLabel J p'.1) :
    entryContract C X p p'=0 := by
  unfold entryContract
  apply Finset.sum_eq_zero
  intro d _
  apply Finset.sum_eq_zero
  intro d' _
  rw [hC (p.1,d) (p'.1,d') h,zero_mul]

#print axioms variableCompletion_labelSupport
#print axioms entryContract_preserves_labelSupport
end
end LeanSuite.PPTSlot
