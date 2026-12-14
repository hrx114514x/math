import Suite.PPTV24QuantSourceLForm
import Suite.PPTV24QuantSourceGroupBudget
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
set_option maxHeartbeats 1900000
variable {A P : Type} {k s : ℕ} [Fintype A] [Fintype P]
local notation "X" => QuantTestAssignment P k
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "O" => (Fin k × Fin s)

theorem quant_source_label_sum_fixed_groups {R : Type} [AddCommMonoid R]
    (F : L→R) (g t : QuantGroup) (ne : g≠t) :
    (∑ l : L,if l.2.1.1=(g,t) then F l else 0)=
      ∑ q : X,∑ i : O,∑ j : O,F (quantSourcePairLabel q (g,i) (t,j) ne) := by
  classical
  rw [show (∑ l : L,if l.2.1.1=(g,t) then F l else 0)=
      ∑ q : X,∑ l : QuantOrderedPair k s,if l.1.1=(g,t) then F (q,l) else 0
      from (Fintype.sum_prod_type (f:=fun l : L => if l.2.1.1=(g,t) then F l else 0))]
  apply Finset.sum_congr rfl
  intro q _
  rw [show (∑ l : QuantOrderedPair k s,if l.1.1=(g,t) then F (q,l) else 0)=
      ∑ e : QuantOrderedGroups,∑ i : O×O,if e.1=(g,t) then F (q,e,i) else 0
      from (Fintype.sum_prod_type (f:=fun l : QuantOrderedPair k s => if l.1.1=(g,t) then F (q,l) else 0))]
  rw [Finset.sum_eq_single (⟨(g,t),ne⟩:QuantOrderedGroups)]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp [quantSourcePairLabel]
  · intro e _ not
    have ne' : e.1≠(g,t) := fun h=>not (Subtype.ext h)
    simp [ne']
  · simp

def quantSourceDiagByTest (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (z : L×D→ℂ) (p : X) : ℝ :=
  ∑ i : O,∑ j : O,quantSourceDiagEval x u z (quantSourcePairLabel p (0,i) (1,j) (by change (0:QuantGroup) ≠ 1; decide))

def quantSourceCrossByTest (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (z : L×D→ℂ) (p q : X) : ℝ :=
  ∑ i : O,∑ j : O,∑ a : O,∑ b : O,
    quantSourceCrossEval x u z (quantSourcePairLabel p (0,i) (1,j) (by change (0:QuantGroup) ≠ 1; decide))
      (quantSourcePairLabel q (2,a) (3,b) (by change (2:QuantGroup) ≠ 3; decide))

theorem quant_source_L_form_by_tests (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (z : L×D→ℂ) (o : X→ℕ) :
    (form (quantSourceL x u o) z z).re =
      (∑ p,quantSourceDiagByTest x u z p)+
      ∑ p,∑ q,if o p<o q then quantSourceCrossByTest x u z p q else 0 := by
  classical
  rw [quant_source_L_form_exact]
  congr 1
  · exact quant_source_label_sum_fixed_groups _ 0 1 (by decide)
  · have e (a b : L) :
        (if o a.1<o b.1 ∧ a.2.1.1=((0:QuantGroup),(1:QuantGroup)) ∧
          b.2.1.1=((2:QuantGroup),(3:QuantGroup)) then quantSourceCrossEval x u z a b else 0)=
        if a.2.1.1=((0:QuantGroup),(1:QuantGroup)) then
          if b.2.1.1=((2:QuantGroup),(3:QuantGroup)) then
            if o a.1<o b.1 then quantSourceCrossEval x u z a b else 0 else 0 else 0 := by
      split_ifs <;> simp_all
    simp_rw [e]
    have F (a : L) :
        (∑ b : L, if a.2.1.1=((0:QuantGroup),(1:QuantGroup)) then
          if b.2.1.1=((2:QuantGroup),(3:QuantGroup)) then
            if o a.1<o b.1 then quantSourceCrossEval x u z a b else 0 else 0 else 0)=
        if a.2.1.1=((0:QuantGroup),(1:QuantGroup)) then
          ∑ b : L, if b.2.1.1=((2:QuantGroup),(3:QuantGroup)) then
            if o a.1<o b.1 then quantSourceCrossEval x u z a b else 0 else 0 else 0 := by
      split_ifs <;> simp_all
    simp_rw [F]
    rw [quant_source_label_sum_fixed_groups _ 0 1 (by decide)]
    apply Finset.sum_congr rfl
    intro p hp
    simp_rw [quant_source_label_sum_fixed_groups _ 2 3 (by decide)]
    have E := show (∑ i : O, ∑ j : O, ∑ q : X, (∑ a : O, ∑ b : O,
      if o p < o q then quantSourceCrossEval x u z
        (quantSourcePairLabel p (0,i) (1,j) (by change (0:QuantGroup) ≠ 1; decide))
        (quantSourcePairLabel q (2,a) (3,b) (by change (2:QuantGroup) ≠ 3; decide)) else 0)) =
      ∑ q : X, ∑ i : O, ∑ j : O, ∑ a : O, ∑ b : O,
      if o p < o q then quantSourceCrossEval x u z
        (quantSourcePairLabel p (0,i) (1,j) (by change (0:QuantGroup) ≠ 1; decide))
        (quantSourcePairLabel q (2,a) (3,b) (by change (2:QuantGroup) ≠ 3; decide)) else 0 from by
        simp_rw [Finset.sum_comm (s:= (Finset.univ : Finset O)) (t:= (Finset.univ : Finset X))]
    refine (Eq.trans ?_ E).trans ?_
    · rfl
    apply Finset.sum_congr rfl
    intro q hq
    by_cases h : o p<o q
    · simp only [quantSourcePairLabel,if_pos h,quantSourceCrossByTest]
    · simp [quantSourcePairLabel,h]

#print axioms quant_source_L_form_by_tests
end
end LeanSuite.PPTSlot

