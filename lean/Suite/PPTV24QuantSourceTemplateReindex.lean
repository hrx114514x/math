import Suite.PPTV24QuantSourceLReindex
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
variable {P : Type} {k s : ℕ} [Fintype P]
local notation "X" => QuantTestAssignment P k
local notation "L" => QuantNewLabel P k s
local notation "O" => (Fin k × Fin s)
theorem quant_source_label_template_reindex {T : Type} [AddCommMonoid T]
    (d : L→T) (f : L→L→T) (o : X→ℕ) :
    (∑ l : L,if l.2.1.1=((0:QuantGroup),(1:QuantGroup)) then d l else 0)+
      (∑ l : L,∑ j : L,if o l.1<o j.1 ∧ l.2.1.1=((0:QuantGroup),(1:QuantGroup)) ∧
        j.2.1.1=((2:QuantGroup),(3:QuantGroup)) then f l j else 0)=
      (∑ p : X,∑ i : O,∑ j : O,d (quantSourcePairLabel p (0,i) (1,j) (by change (0:QuantGroup) ≠ 1; decide)))+
      ∑ p : X,∑ q : X, if o p<o q then ∑ i : O,∑ j : O,∑ a : O,∑ b : O,
        f (quantSourcePairLabel p (0,i) (1,j) (by change (0:QuantGroup) ≠ 1; decide))
        (quantSourcePairLabel q (2,a) (3,b) (by change (2:QuantGroup) ≠ 3; decide)) else 0 := by
  classical
  congr 1
  · exact quant_source_label_sum_fixed_groups _ 0 1 (by decide)
  · have e (a b : L) :
        (if o a.1<o b.1 ∧ a.2.1.1=((0:QuantGroup),(1:QuantGroup)) ∧
          b.2.1.1=((2:QuantGroup),(3:QuantGroup)) then f a b else 0)=
        if a.2.1.1=((0:QuantGroup),(1:QuantGroup)) then
          if b.2.1.1=((2:QuantGroup),(3:QuantGroup)) then
            if o a.1<o b.1 then f a b else 0 else 0 else 0 := by
      split_ifs <;> simp_all
    simp_rw [e]
    have F (a : L) :
        (∑ b : L, if a.2.1.1=((0:QuantGroup),(1:QuantGroup)) then
          if b.2.1.1=((2:QuantGroup),(3:QuantGroup)) then
            if o a.1<o b.1 then f a b else 0 else 0 else 0)=
        if a.2.1.1=((0:QuantGroup),(1:QuantGroup)) then
          ∑ b : L, if b.2.1.1=((2:QuantGroup),(3:QuantGroup)) then
            if o a.1<o b.1 then f a b else 0 else 0 else 0 := by
      split_ifs <;> simp_all
    simp_rw [F]
    rw [quant_source_label_sum_fixed_groups _ 0 1 (by decide)]
    apply Finset.sum_congr rfl
    intro p hp
    simp_rw [quant_source_label_sum_fixed_groups _ 2 3 (by decide)]
    have E := show (∑ i : O, ∑ j : O, ∑ q : X, (∑ a : O, ∑ b : O,
      if o p < o q then f
        (quantSourcePairLabel p (0,i) (1,j) (by change (0:QuantGroup) ≠ 1; decide))
        (quantSourcePairLabel q (2,a) (3,b) (by change (2:QuantGroup) ≠ 3; decide)) else 0)) =
      ∑ q : X, ∑ i : O, ∑ j : O, ∑ a : O, ∑ b : O,
      if o p < o q then f
        (quantSourcePairLabel p (0,i) (1,j) (by change (0:QuantGroup) ≠ 1; decide))
        (quantSourcePairLabel q (2,a) (3,b) (by change (2:QuantGroup) ≠ 3; decide)) else 0 from by
        simp_rw [Finset.sum_comm (s:= (Finset.univ : Finset O)) (t:= (Finset.univ : Finset X))]
    refine (Eq.trans ?_ E).trans ?_
    · rfl
    apply Finset.sum_congr rfl
    intro q hq
    by_cases h : o p<o q
    · simp only [quantSourcePairLabel,if_pos h]
    · simp [quantSourcePairLabel,h]


#print axioms quant_source_label_template_reindex
end
end LeanSuite.PPTSlot

