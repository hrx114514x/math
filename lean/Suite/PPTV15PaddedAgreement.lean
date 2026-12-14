import Suite.PPTV15LabelPadding

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "D" => (R→A)
local notation "L" => Q×R×R×F×F
local notation "Z" => L×D→ℂ

def allowedMarkLabel (J : Q→R→Finset F) (p : L) : Prop :=
  p.2.2.2.1∈J p.1 p.2.1 ∧ p.2.2.2.2∈J p.1 p.2.2.1

def restrictLabelSpaces (J : Q→R→Finset F) (X : L→Submodule ℂ (D→ℂ)) (p : L) :
    Submodule ℂ (D→ℂ) := by
  classical
  exact if allowedMarkLabel J p then X p else ⊥

def extendPaddedState (J : Q→R→Finset F) (hn : ∀ q r, (J q r).Nonempty) (z : Z) : Z :=
  fun i => z (completeLabel J hn i.1,i.2)

theorem completeLabel_valid (J : Q→R→Finset F) (hn : ∀ q r, (J q r).Nonempty) (p : L) :
    allowedMarkLabel J (completeLabel J hn p) :=
  ⟨completeMark_mem J hn _ _ _,completeMark_mem J hn _ _ _⟩

theorem completeLabel_eq_of_valid (J : Q→R→Finset F) (hn : ∀ q r, (J q r).Nonempty)
    (p : L) (hp : allowedMarkLabel J p) : completeLabel J hn p=p := by
  rcases p with ⟨q,r,s,i,j⟩
  change i∈J q r ∧ j∈J q s at hp
  simp [completeLabel,completeMark,hp.1,hp.2]

/-- The paper's genuine variable J_{qr} label sets can use the
uniform padded proof: an original overlap functional extends via a
valid label, and every padded zero direction adds no new condition. -/
theorem variable_label_agreement_extends
    (α : A→ℂ) (S : Q→Finset R) (u : Q→R→F→A→ℂ) (J : Q→R→Finset F)
    (hn : ∀ q r, (J q r).Nonempty) (hz : ∀ q r j, j∉J q r → u q r j=0)
    (z : Z) (h : WithinTestAgreement (restrictLabelSpaces J (actualTestSpace α S u)) z) :
    WithinTestAgreement (actualTestSpace α S u) (extendPaddedState J hn z) := by
  intro p q v eq hp hq
  have hp' : v∈restrictLabelSpaces J (actualTestSpace α S u) (completeLabel J hn p) := by
    rw [restrictLabelSpaces,if_pos (completeLabel_valid J hn p)]
    exact (paddedLabel_le_completedLabel α S u J hn hz p) hp
  have hq' : v∈restrictLabelSpaces J (actualTestSpace α S u) (completeLabel J hn q) := by
    rw [restrictLabelSpaces,if_pos (completeLabel_valid J hn q)]
    exact (paddedLabel_le_completedLabel α S u J hn hz q) hq
  exact h (completeLabel J hn p) (completeLabel J hn q) v eq hp' hq'

#print axioms variable_label_agreement_extends
end
end LeanSuite.PPTSlot
