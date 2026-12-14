import Suite.PPTV15RealBlock

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {L D : Type}
local notation "M" => Matrix (L×D) (L×D) ℂ

theorem ptWord_add (X Y : M) : ptWord (X+Y)=ptWord X+ptWord Y := rfl
theorem ptWord_smul (c : ℂ) (X : M) : ptWord (c•X)=c•ptWord X := rfl
theorem ptWord_sum {I : Type} (s : Finset I) (f : I→M) : ptWord (∑ i∈s, f i)=∑ i∈s, ptWord (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,ptWord_add,ih]

theorem ptWord_conjTranspose (X : M) : ptWord Xᴴ=(ptWord X)ᴴ := rfl

theorem ptWord_completion (P C0 C1 : M) (t r : ℂ)
    (hP : ptWord P=P) (h0 : ptWord C0=C0) (h1 : ptWord C1=C1) :
    ptWord (C1+t•P+r•C0)=C1+t•P+r•C0 := by
  simp only [ptWord_add,ptWord_smul,hP,h0,h1]

theorem matrix_transpose_of_real_hermitian (X : M)
    (hX : X.IsHermitian) (hr : ∀ i j, star (X i j)=X i j) : Xᵀ=X := by
  ext i j
  have e := congrFun (congrFun (show Xᴴ=X from hX) i) j
  simpa only [Matrix.conjTranspose_apply,Matrix.transpose_apply,hr] using e

theorem real_completion_both_pt (P C0 C1 : M) (t r : ℂ)
    (hX : (C1+t•P+r•C0).IsHermitian)
    (hr : ∀ i j, star ((C1+t•P+r•C0) i j)=(C1+t•P+r•C0) i j)
    (hP : ptWord P=P) (h0 : ptWord C0=C0) (h1 : ptWord C1=C1) :
    ptWord (C1+t•P+r•C0)=C1+t•P+r•C0 ∧ ptLabel (C1+t•P+r•C0)=C1+t•P+r•C0 := by
  have e := ptWord_completion P C0 C1 t r hP h0 h1
  exact ⟨e,ptLabel_of_symmetric_ptWord _ (matrix_transpose_of_real_hermitian _ hX hr) e⟩

#print axioms real_completion_both_pt
end
end LeanSuite.PPTSlot
