import Suite.PPTV24QuantSourceLRawMass
import Suite.PPTV24QuantSourceTemplateReindex
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 3000000
variable {A B P : Type} {k s : ℕ} [Fintype A] [Fintype B] [Fintype P]
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "Y" => (QuantSlot k→B)
local notation "X" => QuantTestAssignment P k
local notation "O" => Fin k×Fin s

def quantSourceDiagMassByTest (R : Matrix (D×Y) (D×Y) ℂ)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (p : X) : ℂ :=
  ∑ i : O,∑ j : O,quantSourceDiagSymForm R x u
    (quantSourcePairLabel p (0,i) (1,j) (by change (0:QuantGroup)≠1; decide))

def quantSourceCrossMassByTest (R : Matrix (D×Y) (D×Y) ℂ)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (p q : X) : ℂ :=
  ∑ i : O,∑ j : O,∑ a : O,∑ b : O,quantSourceCrossSymForm R x u
    (quantSourcePairLabel p (0,i) (1,j) (by change (0:QuantGroup)≠1; decide))
    (quantSourcePairLabel q (2,a) (3,b) (by change (2:QuantGroup)≠3; decide))

theorem quant_source_test_mask_value [DecidableEq X] (p : X) (l : L) :
    quantSourceTestMask p l=(if l.1=p then (1:ℂ) else 0) := by
  unfold quantSourceTestMask quantSourceTestVector
  split_ifs <;> simp_all

theorem quant_source_indicator_pair_sum {Q : Type} [Fintype Q] [DecidableEq Q]
    (ord : Q→ℕ) (G : Q→Q→ℂ) (p q : Q) :
    (∑ a,∑ b,if ord a<ord b then if a=p ∧ b=q then G a b else 0 else 0)=
    if ord p<ord q then G p q else 0 := by
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro x _ h; simp [h]
    · simp
  · intro x _ h; simp [h]
  · simp

theorem quant_source_indicator_mul (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1:ℂ) else 0)*(if q then 1 else 0)=(if p ∧ q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

theorem quant_source_L_test_mass_reindexed [DecidableEq X]
    (R : Matrix (D×Y) (D×Y) ℂ) (x : A→ℂ) (u : P→Fin s→A→ℂ) (o : X→ℕ) (p q : X) :
    quantSourceTestMass R (quantSourceL x u o) (quantSourceTestMask p) (quantSourceTestMask q)=
    (if p=q then quantSourceDiagMassByTest R x u p else 0)+
    (if o p<o q then quantSourceCrossMassByTest R x u p q else 0)+
    (if o q<o p then quantSourceCrossMassByTest R x u q p else 0) := by
  classical
  let c : L→ℂ := quantSourceTestMask p
  let d : L→ℂ := quantSourceTestMask q
  let H := quantSourceDiagMassByTest R x u
  let G := quantSourceCrossMassByTest R x u
  rw [quant_source_L_test_mass_raw,quant_source_label_template_reindex]
  have hd (a : X) (i j : O) :
      quantSourceTestMask p (quantSourcePairLabel a (0,i) (1,j) (by change (0:QuantGroup)≠1; decide)) *
      quantSourceTestMask q (quantSourcePairLabel a (0,i) (1,j) (by change (0:QuantGroup)≠1; decide)) =
      if a=p ∧ a=q then 1 else 0 := by
    simp only [quant_source_test_mask_value]
    change ((if a=p then (1:ℂ) else 0)*(if a=q then (1:ℂ) else 0))=_
    exact quant_source_indicator_mul (a=p) (a=q)
  have diag (a : X) :
      (∑ i : O,∑ j : O,quantSourceDiagSymForm R x u
        (quantSourcePairLabel a (0,i) (1,j) (by change (0:QuantGroup)≠1; decide)) *
        (c (quantSourcePairLabel a (0,i) (1,j) (by change (0:QuantGroup)≠1; decide)) *
         d (quantSourcePairLabel a (0,i) (1,j) (by change (0:QuantGroup)≠1; decide))))=
      if a=p ∧ a=q then H a else 0 := by
    simp only [c,d,hd]
    by_cases h : a=p ∧ a=q
    · simp only [if_pos h,mul_one]; rfl
    · simp only [if_neg h,mul_zero,Finset.sum_const_zero]
  simp only [←show c=quantSourceTestMask p from rfl,←show d=quantSourceTestMask q from rfl,diag]
  have diagAll : (∑ a : X,if a=p ∧ a=q then H a else 0)=if p=q then H p else 0 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro j _ h; simp [h]
    · simp
  rw [diagAll,add_assoc]
  congr 1
  have hx (a b : X) (i j r s' : O) :
      let l := quantSourcePairLabel a (0,i) (1,j) (by change (0:QuantGroup)≠1; decide)
      let t := quantSourcePairLabel b (2,r) (3,s') (by change (2:QuantGroup)≠3; decide)
      c l*d t+c t*d l =
      (if a=p ∧ b=q then 1 else 0)+(if a=q ∧ b=p then 1 else 0) := by
    dsimp only [c,d]
    simp only [quant_source_test_mask_value]
    change ((if a=p then (1:ℂ) else 0)*(if b=q then 1 else 0)+
      (if b=p then 1 else 0)*(if a=q then 1 else 0))=_
    rw [quant_source_indicator_mul (a=p) (b=q),quant_source_indicator_mul (b=p) (a=q)]
    by_cases h : b=p ∧ a=q
    · have e : a=q ∧ b=p := ⟨h.2,h.1⟩
      rw [if_pos h,if_pos e]
    · have e : ¬(a=q ∧ b=p) := fun z=>h ⟨z.2,z.1⟩
      rw [if_neg h,if_neg e]
  simp only [hx]
  have fact (a b : X) :
      (∑ i : O,∑ j : O,∑ r : O,∑ s' : O,quantSourceCrossSymForm R x u
        (quantSourcePairLabel a (0,i) (1,j) (by change (0:QuantGroup)≠1; decide))
        (quantSourcePairLabel b (2,r) (3,s') (by change (2:QuantGroup)≠3; decide)) *
        ((if a=p ∧ b=q then 1 else 0)+(if a=q ∧ b=p then 1 else 0)))=
      (if a=p ∧ b=q then G a b else 0)+(if a=q ∧ b=p then G a b else 0) := by
    simp only [mul_add,Finset.sum_add_distrib]
    have mov (cond : Prop) [Decidable cond] :
        (∑ i : O,∑ j : O,∑ r : O,∑ s' : O,quantSourceCrossSymForm R x u
          (quantSourcePairLabel a (0,i) (1,j) (by change (0:QuantGroup)≠1; decide))
          (quantSourcePairLabel b (2,r) (3,s') (by change (2:QuantGroup)≠3; decide)) *
          (if cond then 1 else 0))=(if cond then G a b else 0) := by
      by_cases c : cond
      · simp only [if_pos c,mul_one]; rfl
      · simp only [if_neg c,mul_zero,Finset.sum_const_zero]
    exact congrArg₂ (·+·) (mov (a=p ∧ b=q)) (mov (a=q ∧ b=p))
  simp only [fact]
  have E (a b : X) :
      (if o a<o b then (if a=p ∧ b=q then G a b else 0)+(if a=q ∧ b=p then G a b else 0) else 0)=
        (if o a<o b then if a=p ∧ b=q then G a b else 0 else 0)+
        (if o a<o b then if a=q ∧ b=p then G a b else 0 else 0) := by
    by_cases h : o a<o b
    · simp only [if_pos h]
    · simp only [if_neg h,add_zero]
  simp only [E,Finset.sum_add_distrib,quant_source_indicator_pair_sum,G]

#print axioms quant_source_L_test_mass_reindexed
end
end LeanSuite.PPTSlot

