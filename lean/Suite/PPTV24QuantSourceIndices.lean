import Suite.PPTV24GroupTelescoping
namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000

abbrev QuantGroup := Fin 4
abbrev QuantSlot (k : ℕ) := QuantGroup × Fin k
abbrev QuantChoice (k s : ℕ) := QuantGroup × Fin k × Fin s
abbrev QuantOrderedGroups := {g : QuantGroup × QuantGroup // g.1≠g.2}
abbrev QuantOrderedPair (k s : ℕ) := QuantOrderedGroups × (Fin k × Fin s) × (Fin k × Fin s)
abbrev QuantTestAssignment (P : Type) (k : ℕ) := QuantSlot k → P
abbrev QuantNewLabel (P : Type) (k s : ℕ) := QuantTestAssignment P k × QuantOrderedPair k s

def quantFirstChoice {k s : ℕ} (p : QuantOrderedPair k s) : QuantChoice k s :=
  (p.1.1.1,p.2.1)
def quantSecondChoice {k s : ℕ} (p : QuantOrderedPair k s) : QuantChoice k s :=
  (p.1.1.2,p.2.2)

theorem quant_ordered_groups_card : Fintype.card QuantOrderedGroups=12 := by decide

theorem quant_ordered_pair_card (k s : ℕ) :
    Fintype.card (QuantOrderedPair k s)=12*k^2*s^2 := by
  simp only [QuantOrderedPair,Fintype.card_prod,Fintype.card_fin,quant_ordered_groups_card]
  ring

theorem quant_new_labels_card (P : Type) [Fintype P] (k s : ℕ) :
    Fintype.card (QuantNewLabel P k s)=(Fintype.card P)^(4*k)*(12*k^2*s^2) := by
  simp only [QuantNewLabel,QuantTestAssignment,QuantSlot,QuantGroup,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,quant_ordered_pair_card,quant_ordered_groups_card]
  ring

theorem quant_choices_distinct_groups {k s : ℕ} (p : QuantOrderedPair k s) :
    (quantFirstChoice p).1≠(quantSecondChoice p).1 := p.1.2

variable {A P : Type} {k s : ℕ}
def quantTestDefect (x : A→ℂ) (u : P→Fin s→A→ℂ) [Fintype (Fin s)] (p : P) : A→ℂ :=
  x-∑ j,u p j

def quantChoiceWord (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (p : QuantTestAssignment P k) (c : QuantChoice k s) (r : QuantSlot k) : A→ℂ :=
  if r.1=c.1 then
    telescopingSlotWord x (fun i=>quantTestDefect x u (p (c.1,i))) c.2.1 (u (p (c.1,c.2.1)) c.2.2) r.2
  else x

def quantPairChoiceWord (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (p q : QuantTestAssignment P k) (c e : QuantChoice k s) (r : QuantSlot k) : A→ℂ :=
  if r.1=c.1 then quantChoiceWord x u p c r else quantChoiceWord x u q e r

def quantChoiceDefectWord (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (p q : QuantTestAssignment P k) (c : QuantChoice k s) (g : QuantGroup) (r : QuantSlot k) : A→ℂ :=
  if r.1=g then quantTestDefect x u (q r) else quantChoiceWord x u p c r

theorem quant_choice_word_marks_given_occurrence (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (p : QuantTestAssignment P k) (c : QuantChoice k s) :
    quantChoiceWord x u p c (c.1,c.2.1)=u (p (c.1,c.2.1)) c.2.2 := by
  simp [quantChoiceWord,telescopingSlotWord]

theorem quant_double_word_marks_both_occurrences (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (p q : QuantTestAssignment P k) (c e : QuantChoice k s) (ce : c.1≠e.1) :
    quantPairChoiceWord x u p q c e (c.1,c.2.1)=u (p (c.1,c.2.1)) c.2.2 ∧
    quantPairChoiceWord x u p q c e (e.1,e.2.1)=u (q (e.1,e.2.1)) e.2.2 := by
  simp [quantPairChoiceWord,ce.symm,quant_choice_word_marks_given_occurrence]

theorem quant_defect_word_keeps_mark (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (p q : QuantTestAssignment P k) (c : QuantChoice k s) (g : QuantGroup) (cg : c.1≠g) :
    quantChoiceDefectWord x u p q c g (c.1,c.2.1)=u (p (c.1,c.2.1)) c.2.2 := by
  simp [quantChoiceDefectWord,cg,quant_choice_word_marks_given_occurrence]

#print axioms quant_new_labels_card
#print axioms quant_double_word_marks_both_occurrences
#print axioms quant_defect_word_keeps_mark
end
end LeanSuite.PPTSlot

