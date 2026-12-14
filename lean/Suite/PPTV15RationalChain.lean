import Suite.PPTV15ChoiKraus
import Suite.PPTV15RationalTransitionClosure

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section

/-- The exact rational real PPT certificate used for individual links. -/
def RationalPPTLink {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (X : Matrix (A×B) (A×B) ℂ) : Prop :=
  X.PosSemidef ∧ ptWord X=X ∧ ptLabel X=X ∧ EntryRat X

/-- Rectangular chains track the literal number of factors and permit
different finite intermediate dimensions. -/
inductive RationalPPTChain : (m : ℕ) → (A B : Type) → [Fintype A] → [Fintype B] →
    [DecidableEq A] → [DecidableEq B] → Matrix (A×B) (A×B) ℂ → Prop
| one {A B} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {X : Matrix (A×B) (A×B) ℂ} :
    RationalPPTLink X → RationalPPTChain 1 A B X
| cons {m : ℕ} {A D B} [Fintype A] [Fintype D] [Fintype B]
    [DecidableEq A] [DecidableEq D] [DecidableEq B]
    {X : Matrix (A×D) (A×D) ℂ} {Y : Matrix (D×B) (D×B) ℂ} :
    RationalPPTLink X → RationalPPTChain m D B Y →
    RationalPPTChain (m+1) A B (entryContract X Y)

variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B]

theorem rational_ppt_link_tensor (X : Matrix (A×B) (A×B) ℂ) (hX : RationalPPTLink X) :
    RationalPPTLink (partyTensorPower fun _ : R => X) := by
  obtain ⟨p,w,l,e⟩ := hX
  refine ⟨partyTensorPower_pos _ (fun _ => p),?_,?_,partyTensorPower_entryRat _ (fun _ => e)⟩
  · rw [ptWord_partyTensorPower]
    simp only [w]
  · rw [ptLabel_partyTensorPower]
    simp only [l]

/-- Tensoring an actual chain does not increase its link count; the
equalities are literal Choi composition identities. -/
theorem rational_ppt_chain_tensor {m : ℕ} (X : Matrix (A×B) (A×B) ℂ)
    (hX : RationalPPTChain m A B X) :
    RationalPPTChain m (R→A) (R→B) (partyTensorPower fun _ : R => X) := by
  induction hX with
  | one h => exact RationalPPTChain.one (rational_ppt_link_tensor _ h)
  | cons h _ ih =>
    rw [tensor_entryContract]
    exact RationalPPTChain.cons (rational_ppt_link_tensor _ h) ih

#print axioms rational_ppt_chain_tensor
end
end LeanSuite.PPTSlot
