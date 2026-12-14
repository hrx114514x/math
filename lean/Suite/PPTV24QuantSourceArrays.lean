import Suite.PPTV24QuantSourceIndices
import Suite.PPTV24QuantTemplatesPT
import Suite.PPTV24FlagBathCP
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
variable {A P : Type} {k s : ℕ}
local notation "X" => QuantTestAssignment P k
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "M" => Matrix (L×D) (L×D) ℂ

abbrev QuantSourceChoice (P : Type) (k s : ℕ) := QuantTestAssignment P k × QuantChoice k s
abbrev QuantSourceTwoChoices (P : Type) (k s : ℕ) :=
  {w : QuantSourceChoice P k s × QuantSourceChoice P k s // w.1.2.1≠w.2.2.1}
abbrev QuantSourceFilled (P : Type) (k s : ℕ) := QuantSourceChoice P k s ⊕ QuantSourceTwoChoices P k s

def quantSourceCarries (l : L) (w : QuantSourceChoice P k s) : Prop :=
  l.1=w.1 ∧ (w.2=quantFirstChoice l.2 ∨ w.2=quantSecondChoice l.2)

def quantSourceCarriesFilled (l : L) (e : QuantSourceFilled P k s) : Prop :=
  match e with
  | .inl w => quantSourceCarries l w
  | .inr w => quantSourceCarries l w.1.1 ∨ quantSourceCarries l w.1.2

def quantSourceFilledVec (x : A→ℂ) (u : P→Fin s→A→ℂ) (e : QuantSourceFilled P k s) : D→ℂ :=
  match e with
  | .inl w => tensorProductVec (quantChoiceWord x u w.1 w.2)
  | .inr w => tensorProductVec (quantPairChoiceWord x u w.1.1.1 w.1.2.1 w.1.1.2 w.1.2.2)

def quantSourceSingleVec (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (w : QuantSourceChoice P k s) : D→ℂ := tensorProductVec (quantChoiceWord x u w.1 w.2)

def quantSourceDoubleVec (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (w z : QuantSourceChoice P k s) : D→ℂ := tensorProductVec (quantPairChoiceWord x u w.1 z.1 w.2 z.2)

def quantSourceDefectVec (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (w : QuantSourceChoice P k s) (o : X) (g : QuantGroup) : D→ℂ :=
  tensorProductVec (quantChoiceDefectWord x u w.1 o w.2 g)

def quantSourceBasis [DecidableEq L] (l : L) : L→ℂ := Pi.single l 1

def quantSourceGram (v : L×D→ℂ) : M := pairOuter v v

variable [Fintype A] [Fintype P]

def quantSourceU (x : A→ℂ) (u : P→Fin s→A→ℂ) : M := by
  classical
  exact ∑ e : QuantSourceFilled P k s, ∑ l : L,
    if quantSourceCarriesFilled l e then
      quantSourceGram (prodVec (quantSourceBasis l) (quantSourceFilledVec x u e))
    else 0

def quantSourceD0 (x : A→ℂ) (u : P→Fin s→A→ℂ) : M := by
  classical
  exact ∑ e : QuantSourceFilled P k s, ∑ l : L, ∑ l' : L,
    if l.1=l'.1 ∧ quantSourceCarriesFilled l e ∧ quantSourceCarriesFilled l' e then
      quantSourceGram (prodVec (quantSourceBasis l-quantSourceBasis l') (quantSourceFilledVec x u e))
    else 0

def quantSourceE (x : A→ℂ) (u : P→Fin s→A→ℂ) : M := by
  classical
  exact ∑ w : QuantSourceChoice P k s, ∑ l : L, ∑ o : X, ∑ g : QuantGroup,
    if quantSourceCarries l w ∧ w.2.1≠g then
      quantSourceGram (prodVec (quantSourceBasis l) (quantSourceDefectVec x u w o g))
    else 0

def quantSourceL (x : A→ℂ) (u : P→Fin s→A→ℂ) (order : X→ℕ) : M := by
  classical
  exact (∑ l : L,
      if l.2.1.1=((0:QuantGroup),(1:QuantGroup)) then
        (pairOuter (quantSourceBasis l) (quantSourceBasis l)) ⊗ₖ
          (symmetricOuter (quantSourceSingleVec x u (l.1,quantFirstChoice l.2))
            (quantSourceSingleVec x u (l.1,quantSecondChoice l.2)))
      else 0) +
    (∑ l : L, ∑ l' : L,
      if order l.1<order l'.1 ∧ l.2.1.1=((0:QuantGroup),(1:QuantGroup)) ∧
          l'.2.1.1=((2:QuantGroup),(3:QuantGroup)) then
        (2:ℂ) • ((symmetricOuter (quantSourceBasis l) (quantSourceBasis l')) ⊗ₖ
            (symmetricOuter (quantSourceDoubleVec x u (l.1,quantFirstChoice l.2) (l'.1,quantFirstChoice l'.2))
              (quantSourceDoubleVec x u (l.1,quantSecondChoice l.2) (l'.1,quantSecondChoice l'.2))))
      else 0)

theorem quant_source_psd_finite_sum {I J : Type} [Fintype J] (S : Finset I)
    (f : I→Matrix J J ℂ) (h : ∀ i∈S,(f i).PosSemidef) : (∑ i∈S,f i).PosSemidef := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact Matrix.PosSemidef.add (h a (Finset.mem_insert_self _ _))
      (ih (fun _ hi=>h _ (Finset.mem_insert_of_mem hi)))

theorem quant_source_gram_arrays_pos (x : A→ℂ) (u : P→Fin s→A→ℂ) :
    (quantSourceU (k:=k) x u).PosSemidef ∧
    (quantSourceD0 (k:=k) x u).PosSemidef ∧
    (quantSourceE (k:=k) x u).PosSemidef := by
  classical
  refine ⟨?_,?_,?_⟩
  · unfold quantSourceU
    apply quant_source_psd_finite_sum
    intro w _
    apply quant_source_psd_finite_sum
    intro l _
    split_ifs
    · exact flag_outer_psd _
    · exact Matrix.PosSemidef.zero
  · unfold quantSourceD0
    apply quant_source_psd_finite_sum
    intro w _
    apply quant_source_psd_finite_sum
    intro l _
    apply quant_source_psd_finite_sum
    intro l' _
    split_ifs
    · exact flag_outer_psd _
    · exact Matrix.PosSemidef.zero
  · unfold quantSourceE
    apply quant_source_psd_finite_sum
    intro w _
    apply quant_source_psd_finite_sum
    intro l _
    apply quant_source_psd_finite_sum
    intro o _
    apply quant_source_psd_finite_sum
    intro g _
    split_ifs
    · exact flag_outer_psd _
    · exact Matrix.PosSemidef.zero

#print axioms quant_source_gram_arrays_pos
end
end LeanSuite.PPTSlot

