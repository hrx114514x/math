import Suite.PPTV24QuantSourceArrays
import Suite.PPTV24QuantLabelSupport
namespace LeanSuite.PPTSlot
open Set
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1800000
variable {A P : Type} {k s : ℕ} [Fintype A] [Fintype P]
local notation "X" => QuantTestAssignment P k
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "M" => Matrix (L×D) (L×D) ℂ

def quantChoiceSlot (w : QuantChoice k s) : QuantSlot k := (w.1,w.2.1)

def quantSourceMarker (u : P→Fin s→A→ℂ) (l : L) : Submodule ℂ (D→ℂ) :=
  let c := quantFirstChoice l.2
  let e := quantSecondChoice l.2
  Submodule.span ℂ (quantitativeMarkedWords (quantChoiceSlot c) (quantChoiceSlot e)
    (u (l.1 (quantChoiceSlot c)) c.2.2) (u (l.1 (quantChoiceSlot e)) e.2.2))

theorem quant_marked_carries_word
    (u : P→Fin s→A→ℂ) (l : L) (w : QuantSourceChoice P k s)
    (c : quantSourceCarries l w) (a : QuantSlot k→A→ℂ)
    (m : a (quantChoiceSlot w.2)=u (w.1 (quantChoiceSlot w.2)) w.2.2.2) :
    tensorProductVec a∈quantSourceMarker u l := by
  unfold quantSourceMarker
  apply Submodule.subset_span
  refine ⟨a,?_,rfl⟩
  obtain ⟨q,d⟩ := c
  rw [←q] at m
  rcases d with d|d
  · exact Or.inl (d ▸ m)
  · exact Or.inr (d ▸ m)

theorem quant_source_filled_carries_span
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (l : L) (e : QuantSourceFilled P k s)
    (h : quantSourceCarriesFilled l e) :
    quantSourceFilledVec x u e∈quantSourceMarker u l := by
  rcases e with w|w
  · exact quant_marked_carries_word u l w h _ (quant_choice_word_marks_given_occurrence x u w.1 w.2)
  · have m := quant_double_word_marks_both_occurrences x u w.1.1.1 w.1.2.1 w.1.1.2 w.1.2.2 w.2
    rcases h with h|h
    · exact quant_marked_carries_word u l w.1.1 h _ m.1
    · exact quant_marked_carries_word u l w.1.2 h _ m.2

theorem quant_source_defect_carries_span (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (l : L) (w : QuantSourceChoice P k s) (q : X) (g : QuantGroup)
    (h : quantSourceCarries l w) (ne : w.2.1≠g) :
    quantSourceDefectVec x u w q g∈quantSourceMarker u l :=
  quant_marked_carries_word u l w h _ (quant_defect_word_keeps_mark x u w.1 q w.2 g ne)

theorem quant_source_gram_label_row
    (S : Submodule ℂ (D→ℂ)) (l : L) (a : L→ℂ) (b : D→ℂ)
    (br : ∀ p,star (b p)=b p) (h : a l=0 ∨ b∈S) :
    isSupportedAtLabel S l (quantSourceGram (prodVec a b)) := by
  intro row
  have E : (fun p=>quantSourceGram (prodVec a b) row (l,p))=
      (prodVec a b row*star (a l)) • b := by
    funext p
    simp only [quantSourceGram,pairOuter,prodVec,star_mul',br,Pi.smul_apply,smul_eq_mul]
    ring
  rw [E]
  rcases h with eq|hb
  · simp [eq]
  · exact S.smul_mem _ hb

theorem quant_source_Arrays_marked_support
    (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (realFilled : ∀ e : QuantSourceFilled P k s, ∀ a,star (quantSourceFilledVec x u e a)=quantSourceFilledVec x u e a)
    (realDefect : ∀ w : QuantSourceChoice P k s,∀ q : X,∀ g : QuantGroup,∀ a,
      star (quantSourceDefectVec x u w q g a)=quantSourceDefectVec x u w q g a)
    (l : L) :
    isSupportedAtLabel (quantSourceMarker u l) l (quantSourceU x u) ∧
    isSupportedAtLabel (quantSourceMarker u l) l (quantSourceD0 x u) ∧
    isSupportedAtLabel (quantSourceMarker u l) l (quantSourceE x u) := by
  classical
  refine ⟨?_,?_,?_⟩
  · unfold quantSourceU
    apply quant_label_support_sum
    intro e
    apply quant_label_support_sum
    intro a
    split_ifs with h
    · apply quant_source_gram_label_row _ _ _ _ (realFilled e)
      by_cases ea : l=a
      · subst a
        exact Or.inr (quant_source_filled_carries_span x u l e h)
      · exact Or.inl (by simp [quantSourceBasis,Pi.single_apply,ea])
    · intro r
      exact Submodule.zero_mem _
  · unfold quantSourceD0
    apply quant_label_support_sum
    intro e
    apply quant_label_support_sum
    intro a
    apply quant_label_support_sum
    intro b
    split_ifs with h
    · apply quant_source_gram_label_row _ _ _ _ (realFilled e)
      by_cases ea : l=a
      · subst a
        exact Or.inr (quant_source_filled_carries_span x u l e h.2.1)
      · by_cases eb : l=b
        · subst b
          exact Or.inr (quant_source_filled_carries_span x u l e h.2.2)
        · exact Or.inl (by simp [quantSourceBasis,Pi.single_apply,ea,eb])
    · intro r
      exact Submodule.zero_mem _
  · unfold quantSourceE
    apply quant_label_support_sum
    intro w
    apply quant_label_support_sum
    intro a
    apply quant_label_support_sum
    intro q
    apply quant_label_support_sum
    intro g
    split_ifs with h
    · apply quant_source_gram_label_row _ _ _ _ (realDefect w q g)
      by_cases ea : l=a
      · subst a
        exact Or.inr (quant_source_defect_carries_span x u l w q g h.1 h.2)
      · exact Or.inl (by simp [quantSourceBasis,Pi.single_apply,ea])
    · intro r
      exact Submodule.zero_mem _

#print axioms quant_source_Arrays_marked_support
end
end LeanSuite.PPTSlot

