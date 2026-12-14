import Suite.PPTV24QuantTensorSlotKernel
import Suite.PPTV24QuantEntryKernel
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (tensorVec)
noncomputable section
variable {L I A B : Type} [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
local notation "D" => (I→A)
local notation "Y" => (I→B)

def quantitativeMarkedWords (r s : I) (u v : A→ℂ) : Set (D→ℂ) :=
  {w | ∃ a : I→A→ℂ, (a r=u ∨ a s=v) ∧ w=tensorProductVec a}

def leftContractLin (X : Matrix (D×Y) (D×Y) ℂ) (y : Y→ℂ) : (D→ℂ)→ₗ[ℂ]((D×Y)→ℂ) where
  toFun := fun a=>X*ᵥtensorVec a y
  map_add' a b := by
    have eq : tensorVec (a+b) y=tensorVec a y+tensorVec b y := by
      ext p
      simp [tensorVec,add_mul]
    rw [eq,Matrix.mulVec_add]
  map_smul' c a := by
    have eq : tensorVec (c•a) y=c•tensorVec a y := by
      ext p
      simp [tensorVec,mul_assoc]
    simp [eq,Matrix.mulVec_smul]

def leftContractKernel (X : Matrix (D×Y) (D×Y) ℂ) (y : Y→ℂ) : Submodule ℂ (D→ℂ) :=
  LinearMap.ker (leftContractLin X y)

theorem quant_entryContract_marked_word_span_exact
    (C : Matrix (L×D) (L×D) ℂ) (X : I→Matrix (A×B) (A×B) ℂ)
    (l : L) (r s : I) (u v : A→ℂ) (P Q : Matrix B B ℂ)
    (rows : ∀ q : L×D, (fun d=>C q (l,d))∈Submodule.span ℂ (quantitativeMarkedWords r s u v))
    (y : Y→ℂ) (yp : slotAct r P y=y) (yq : slotAct s Q y=y)
    (hp : ∀ b : B→ℂ, X r*ᵥtensorVec u (P*ᵥb)=0)
    (hq : ∀ b : B→ℂ, X s*ᵥtensorVec v (Q*ᵥb)=0) :
    entryContract C (partyTensorPower X)*ᵥtensorVec (Pi.single l (1:ℂ)) y=0 := by
  apply quant_entryContract_zero_from_row_support
  have H : Submodule.span ℂ (quantitativeMarkedWords r s u v)≤leftContractKernel (partyTensorPower X) y := by
    apply Submodule.span_le.mpr
    rintro w ⟨a,h,rfl⟩
    change leftContractLin (partyTensorPower X) y (tensorProductVec a)=0
    change partyTensorPower X *ᵥ tensorVec (tensorProductVec a) y=0
    rcases h with e|e
    · exact quant_partyTensor_projected_slot_kernel X a y r P yp (fun b=>by rw [e]; exact hp b)
    · exact quant_partyTensor_projected_slot_kernel X a y s Q yq (fun b=>by rw [e]; exact hq b)
  exact fun p=>H (rows p)

#print axioms quant_entryContract_marked_word_span_exact
end
end LeanSuite.PPTSlot
