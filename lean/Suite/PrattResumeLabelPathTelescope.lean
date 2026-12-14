import Suite.PrattResumeLabelPositiveBalanceKernel
import Suite.PrattResumeLabelAncestors

namespace Pratt
open scoped BigOperators Classical
noncomputable section

def prattLabelUpWord : ℕ→List ℕ→Prop
  | _, [] => True
  | q, r::w => q∈children r ∧ r.Prime ∧ prattLabelUpWord r w

def prattLabelUpWordProbability (c : ℕ→ℝ) : ℕ→List ℕ→ℝ
  | _, [] => 1
  | q, r::w => prattLabelUpwardKernel c q r * prattLabelUpWordProbability c r w

theorem pratt_label_up_word_prob_telescopes (c : ℕ→ℝ)
    (hc : ∀ q,q.Prime→0<c q) (q : ℕ) (hq : q.Prime) (w : List ℕ) (hw : prattLabelUpWord q w) :
    prattLabelUpWordProbability c q w=c (w.getLastD q)/c q := by
  induction w generalizing q with
  | nil => simp [prattLabelUpWordProbability,(hc q hq).ne']
  | cons r w ih =>
    obtain ⟨hqr,hr,hw'⟩:=hw
    have hL : (r::w).getLastD q=w.getLastD r := by cases w <;> rfl
    rw [prattLabelUpWordProbability,prattLabelUpwardKernel,if_pos hqr,ih r hr hw',hL]
    field_simp [(hc r hr).ne',(hc q hq).ne']
    <;> ring

def prattLabelReverseUpWord : ℕ → List ℕ → List ℕ
  | _, [] => []
  | q, r::w => prattLabelReverseUpWord r w ++ [q]

theorem pratt_label_reverse_up_ends (q : ℕ) (w : List ℕ) :
    (prattLabelReverseUpWord q w).getLastD (w.getLastD q)=q := by
  cases w with
  | nil => rfl
  | cons r w => simp [prattLabelReverseUpWord]

theorem pratt_label_reverse_up_word_mem (q : ℕ) (w : List ℕ) (hw : prattLabelUpWord q w) :
    prattLabelReverseUpWord q w∈prattDownWords (w.getLastD q) := by
  apply (pratt_down_words_mem ..).mpr
  induction w generalizing q with
  | nil => exact trivial
  | cons r w ih =>
    obtain ⟨hqr,_,Hw⟩:=hw
    have hL : (r::w).getLastD q=w.getLastD r := by cases w <;> rfl
    rw [prattLabelReverseUpWord,hL,pratt_down_append,pratt_label_reverse_up_ends]
    exact ⟨ih r Hw,hqr,trivial⟩


theorem pratt_label_reverse_up_word_recover (q : ℕ) (w : List ℕ) :
    (prattLabelReverseUpWord q w).reverse ++ [w.getLastD q]=q::w := by
  induction w generalizing q with
  | nil => rfl
  | cons r w ih =>
    have hL : (r::w).getLastD q=w.getLastD r := by cases w <;> rfl
    rw [prattLabelReverseUpWord,List.reverse_append,hL]
    simpa only [List.reverse_singleton,List.singleton_append,List.cons_append] using
      congrArg (List.cons q) (ih r)

theorem pratt_label_up_words_endpoint_count (q r : ℕ) (W : Finset (List ℕ))
    (hW : ∀ w∈W,prattLabelUpWord q w ∧ w.getLastD q=r) :
    W.card≤vertices r := by
  rw [←pratt_down_words_card r]
  apply Finset.card_le_card_of_injOn (prattLabelReverseUpWord q)
  · intro w hw
    have HH := hW w hw
    rw [←HH.2]
    exact pratt_label_reverse_up_word_mem q w HH.1
  · intro w hw v hv hEq
    have Hw := pratt_label_reverse_up_word_recover q w
    have Hv := pratt_label_reverse_up_word_recover q v
    rw [(hW w hw).2,hEq] at Hw
    rw [(hW v hv).2] at Hv
    exact List.cons.inj (Hw.symm.trans Hv) |>.2

#print axioms pratt_label_up_words_endpoint_count

#print axioms pratt_label_up_word_prob_telescopes
#print axioms pratt_label_reverse_up_word_mem
end
end Pratt
