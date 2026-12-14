import Suite.PPTV15PaddedC1
import Suite.PPTV15ConstructedSupport
import Suite.PPTV15ComplexProjector

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [DecidableEq A] [Nonempty F]
local notation "D" => (R→A)
local notation "L" => Q×R×R×F×F
local notation "M" => Matrix (L×D) (L×D) ℂ
local notation "N" => Matrix D D ℂ

def testMarkMask (J : Q→R→Finset F) : M := by
  classical
  exact Matrix.diagonal fun p => if allowedMarkLabel J p.1 then 1 else 0

theorem masked_labelMatrix (J : Q→R→Finset F) (C : M) (h : LabelMatrixSupport J C) :
    testMarkMask J*C*testMarkMask J=C := by
  classical
  ext a b
  simp only [testMarkMask,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases ha : allowedMarkLabel J a.1 <;> by_cases hb : allowedMarkLabel J b.1
  · simp [ha,hb]
  · simp [ha,hb,h a b (Or.inr hb)]
  · simp [ha,hb,h a b (Or.inl ha)]
  · simp [ha,hb,h a b (Or.inl ha)]

def restrictLocalProjectors (J : Q→R→Finset F) (P : L→N) (p : L) : N := by
  classical
  exact if allowedMarkLabel J p then P p else 0

theorem restrictedLocalProjector_mask_left (J : Q→R→Finset F) (P : L→N) :
    labelProjector (restrictLocalProjectors J P)=testMarkMask J*labelProjector P := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [labelProjector,Matrix.of_apply,testMarkMask,Matrix.diagonal_mul]
  by_cases e : a=b
  · subst b
    by_cases ha : allowedMarkLabel J a <;> simp [ha,restrictLocalProjectors]
  · simp [e]

theorem restrictedLocalProjector_mask_right (J : Q→R→Finset F) (P : L→N) :
    labelProjector (restrictLocalProjectors J P)=labelProjector P*testMarkMask J := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [labelProjector,Matrix.of_apply,testMarkMask,Matrix.mul_diagonal]
  by_cases e : a=b
  · subst b
    by_cases ha : allowedMarkLabel J a <;> simp [ha,restrictLocalProjectors]
  · simp [e]

theorem labelSupport_symmetricPart (J : Q→R→Finset F) (X : M)
    (h : LabelMatrixSupport J X) : LabelMatrixSupport J (symmetricPart X) := by
  intro a b hab
  simp [symmetricPart,h a b hab,h b a hab.symm,Matrix.conjTranspose_apply]

/-- The supported C1 sandwich carries to the manuscript's genuinely
restricted label projector after zero-padding, without adding any
extra unselected subspace to the regularization term. -/
theorem actualC1_variable_label_support_projector (α : A→ℂ) (S : Q→Finset R)
    (u : Q→R→F→A→ℂ) (U : Q→R→F→Submodule ℂ (A→ℂ)) (huU : ∀ q r i, u q r i∈U q r i)
    (J : Q→R→Finset F) (hz : ∀ q r j, j∉J q r → u q r j=0)
    (pick : ∀ q q', q≠q' → ChosenSlots S q q')
    (P : L→N) (hP : ∀ a, (P a).IsHermitian)
    (hFix : ∀ a v, v∈fullTestSpace α S U a → P a*ᵥv=v) :
    let H := labelProjector (restrictLocalProjectors J P)
    H*symmetricPart (assembleC1 α S u pick)*H=symmetricPart (assembleC1 α S u pick) := by
  dsimp only
  let X := symmetricPart (assembleC1 α S u pick)
  let E := labelProjector P
  let T : M := testMarkMask J
  let H := labelProjector (restrictLocalProjectors J P)
  have hX : LabelMatrixSupport J X :=
    labelSupport_symmetricPart J _ (assembleC1_variable_label_support α S u J hz pick)
  have e : E*X*E=X := assembleC1_supported α S u U huU pick P hP hFix
  have h : T*X*T=X := masked_labelMatrix J X hX
  have hl : H=T*E := restrictedLocalProjector_mask_left J P
  have hr : H=E*T := restrictedLocalProjector_mask_right J P
  change H*X*H=X
  calc
    _ = (T*E)*X*(E*T) := by
      conv_lhs => arg 1; arg 1; rw [hl]
      conv_lhs => arg 2; rw [hr]
    _ = T*(E*X*E)*T := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [e,h]

#print axioms actualC1_variable_label_support_projector
end
end LeanSuite.PPTSlot
