import Suite.PPTV24QuantSourceArrays
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 1100000
variable {A P : Type} {k s : ℕ}
local notation "X" => QuantTestAssignment P k
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)

theorem quant_source_defect_reality (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (xr : ∀ a,star (x a)=x a) (ur : ∀ p i a,star (u p i a)=u p i a) (p : P) (a : A) :
    star (quantTestDefect x u p a)=quantTestDefect x u p a := by
  simp [quantTestDefect,Finset.sum_apply,star_sum,xr,ur]

theorem quant_source_choice_word_reality (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (xr : ∀ a,star (x a)=x a) (ur : ∀ p i a,star (u p i a)=u p i a)
    (p : X) (c : QuantChoice k s) (r : QuantSlot k) (a : A) :
    star (quantChoiceWord x u p c r a)=quantChoiceWord x u p c r a := by
  unfold quantChoiceWord telescopingSlotWord
  split_ifs
  · exact quant_source_defect_reality x u xr ur _ _
  · exact ur _ _ _
  · exact xr _
  · exact xr _

theorem quant_source_pair_word_reality (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (xr : ∀ a,star (x a)=x a) (ur : ∀ p i a,star (u p i a)=u p i a)
    (p q : X) (c e : QuantChoice k s) (r : QuantSlot k) (a : A) :
    star (quantPairChoiceWord x u p q c e r a)=quantPairChoiceWord x u p q c e r a := by
  unfold quantPairChoiceWord
  split_ifs <;> exact quant_source_choice_word_reality x u xr ur _ _ _ _

theorem quant_source_choice_defect_word_reality (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (xr : ∀ a,star (x a)=x a) (ur : ∀ p i a,star (u p i a)=u p i a)
    (p q : X) (c : QuantChoice k s) (g : QuantGroup) (r : QuantSlot k) (a : A) :
    star (quantChoiceDefectWord x u p q c g r a)=quantChoiceDefectWord x u p q c g r a := by
  unfold quantChoiceDefectWord
  split_ifs
  · exact quant_source_defect_reality x u xr ur _ _
  · exact quant_source_choice_word_reality x u xr ur _ _ _ _

theorem quant_source_single_vec_reality (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (xr : ∀ a,star (x a)=x a) (ur : ∀ p i a,star (u p i a)=u p i a)
    (w : QuantSourceChoice P k s) (d : D) :
    star (quantSourceSingleVec x u w d)=quantSourceSingleVec x u w d := by
  simp only [quantSourceSingleVec,tensorProductVec,star_prod,quant_source_choice_word_reality x u xr ur]

theorem quant_source_double_vec_reality (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (xr : ∀ a,star (x a)=x a) (ur : ∀ p i a,star (u p i a)=u p i a)
    (w z : QuantSourceChoice P k s) (d : D) :
    star (quantSourceDoubleVec x u w z d)=quantSourceDoubleVec x u w z d := by
  simp only [quantSourceDoubleVec,tensorProductVec,star_prod,quant_source_pair_word_reality x u xr ur]

theorem quant_source_filled_vec_reality (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (xr : ∀ a,star (x a)=x a) (ur : ∀ p i a,star (u p i a)=u p i a)
    (w : QuantSourceFilled P k s) (d : D) :
    star (quantSourceFilledVec x u w d)=quantSourceFilledVec x u w d := by
  rcases w with w|w
  · exact quant_source_single_vec_reality x u xr ur w d
  · exact quant_source_double_vec_reality x u xr ur w.1.1 w.1.2 d

theorem quant_source_defect_vec_reality (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (xr : ∀ a,star (x a)=x a) (ur : ∀ p i a,star (u p i a)=u p i a)
    (w : QuantSourceChoice P k s) (q : X) (g : QuantGroup) (d : D) :
    star (quantSourceDefectVec x u w q g d)=quantSourceDefectVec x u w q g d := by
  simp only [quantSourceDefectVec,tensorProductVec,star_prod,quant_source_choice_defect_word_reality x u xr ur]

#print axioms quant_source_filled_vec_reality
#print axioms quant_source_defect_vec_reality
end
end LeanSuite.PPTSlot

