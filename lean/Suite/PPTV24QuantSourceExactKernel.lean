import Suite.PPTV24QuantSourceLSupport
import Suite.PPTV24QuantSlotProjection
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (tensorVec)
noncomputable section
set_option maxHeartbeats 1800000
variable {A B P : Type} {k s : ℕ} [Fintype A] [Fintype B] [Fintype P] [DecidableEq P]
local notation "I" => QuantSlot k
local notation "D" => (I→A)
local notation "Y" => (I→B)
local notation "L" => QuantNewLabel P k s
local notation "M" => Matrix (L×D) (L×D) ℂ

def quantSourceCompleted (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (order : QuantTestAssignment P k→ℕ) (a b : ℂ) : M :=
  quantSourceL x u order+a•quantSourceU x u+b•(quantSourceD0 x u+quantSourceE x u)

theorem quant_source_completion_marked_support (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (order : QuantTestAssignment P k→ℕ) (a b : ℂ)
    (xr : ∀ i,star (x i)=x i) (ur : ∀ p i z,star (u p i z)=u p i z)
    (l : L) : isSupportedAtLabel (quantSourceMarker u l) l (quantSourceCompleted x u order a b) := by
  obtain ⟨hu,hd,he⟩ := quant_source_Arrays_marked_support x u
    (quant_source_filled_vec_reality x u xr ur) (quant_source_defect_vec_reality x u xr ur) l
  have ls := quant_source_L_marked_support x u order xr ur l
  exact quant_label_support_add _ _ _ _ (quant_label_support_add _ _ _ _ ls
    (quant_label_support_smul _ _ _ hu a)) (quant_label_support_smul _ _ _
      (quant_label_support_add _ _ _ _ hd he) b)

theorem quant_source_real_completion_exact_new_product_zero
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (order : QuantTestAssignment P k→ℕ) (a b : ℂ)
    (xr : ∀ i,star (x i)=x i) (ur : ∀ p i z,star (u p i z)=u p i z)
    (R : Matrix (A×B) (A×B) ℂ) (Proj : P→Fin s→Matrix B B ℂ)
    (id : ∀ p j,Proj p j*Proj p j=Proj p j)
    (old : ∀ p j v,R*ᵥtensorVec (u p j) (Proj p j*ᵥv)=0) (l : L) (y : Y→ℂ) :
    let c := quantFirstChoice l.2
    let e := quantSecondChoice l.2
    let r := quantChoiceSlot c
    let s' := quantChoiceSlot e
    let P₁ := Proj (l.1 r) c.2.2
    let P₂ := Proj (l.1 s') e.2.2
    let y' := slotAct s' P₂ (slotAct r P₁ y)
    entryContract (quantSourceCompleted x u order a b) (partyTensorPower (fun _ : I=>R))
      *ᵥ tensorVec (Pi.single l (1:ℂ)) y'=0 := by
  dsimp only
  let c := quantFirstChoice l.2
  let e := quantSecondChoice l.2
  let r := quantChoiceSlot c
  let s' := quantChoiceSlot e
  let P₁ := Proj (l.1 r) c.2.2
  let P₂ := Proj (l.1 s') e.2.2
  have ne : r≠s' := fun eq=>quant_choices_distinct_groups l.2 (congrArg (fun i : I=>i.1) eq)
  obtain ⟨h₁,h₂⟩ := quant_two_slot_projectors_exact_marks ne P₁ P₂ (id _ _) (id _ _) y
  classical
  have supp := quant_source_completion_marked_support x u order a b xr ur l
  exact quant_entryContract_marked_word_span_exact _ _ l r s' _ _ P₁ P₂ supp _
    h₁ h₂ (old _ _) (old _ _)

#print axioms quant_source_real_completion_exact_new_product_zero
end
end LeanSuite.PPTSlot

