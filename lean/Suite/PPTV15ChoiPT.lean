import Suite.PPTV15ChoiPSD
import Suite.PPTV15CompletionPT
import Suite.PPTV15TensorPSD

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {L D Y : Type} [Fintype L] [Fintype D] [Fintype Y] [DecidableEq L] [DecidableEq D] [DecidableEq Y]
local notation "J" => Matrix (L×D) (L×D) ℂ
local notation "R" => Matrix (D×Y) (D×Y) ℂ

theorem ptWord_entryContract (X : J) (Y : R) :
    ptWord (entryContract X Y) = entryContract X (ptWord Y) := rfl

theorem ptLabel_entryContract (X : J) (Y : R) :
    ptLabel (entryContract X Y) = entryContract (ptLabel X) Y := rfl

theorem entryContract_ppt (X : J) (Y : R)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hpY : (ptWord Y).PosSemidef) :
    (entryContract X Y).PosSemidef ∧ (ptWord (entryContract X Y)).PosSemidef := by
  exact ⟨entryContract_psd X Y hX hY,by rw [ptWord_entryContract]; exact entryContract_psd X _ hX hpY⟩

theorem entryContract_both_pt_fixed (X : J) (Y : R) (hX : ptLabel X=X) (hY : ptWord Y=Y) :
    ptLabel (entryContract X Y)=entryContract X Y ∧ ptWord (entryContract X Y)=entryContract X Y := by
  rw [ptLabel_entryContract,ptWord_entryContract,hX,hY]
  exact ⟨rfl,rfl⟩

section many
variable {T A B : Type} [Fintype T] [DecidableEq T]

theorem ptWord_partyTensorPower (X : T→Matrix (A×B) (A×B) ℂ) :
    ptWord (partyTensorPower X)=partyTensorPower (fun r => ptWord (X r)) := rfl

theorem ptLabel_partyTensorPower (X : T→Matrix (A×B) (A×B) ℂ) :
    ptLabel (partyTensorPower X)=partyTensorPower (fun r => ptLabel (X r)) := rfl
end many

#print axioms entryContract_ppt
#print axioms ptWord_partyTensorPower
end
end LeanSuite.PPTSlot
