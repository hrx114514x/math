import Suite.PPTV24QuantSourceFormBudget
import Suite.PPTV24QuantSourceReplacements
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

def quantSourcePairLabel (p : X) (c e : QuantChoice k s) (ne : c.1≠e.1) : L :=
  (p,⟨(c.1,e.1),ne⟩,c.2,e.2)

theorem quant_source_pair_label_carries (p : X) (c e : QuantChoice k s) (ne : c.1≠e.1) :
    quantSourceCarries (quantSourcePairLabel p c e ne) (p,c) ∧
    quantSourceCarries (quantSourcePairLabel p c e ne) (p,e) :=
  ⟨⟨rfl,Or.inl (Prod.eta _)⟩,⟨rfl,Or.inr (Prod.eta _)⟩⟩

theorem quant_source_choice_has_carrying_label (w : QuantSourceChoice P k s) :
    ∃ l : L,quantSourceCarries l w := by
  let g : QuantGroup := if w.2.1=0 then 1 else 0
  have ne : w.2.1≠g := by
    unfold g
    split_ifs with h
    · rw [h]; decide
    · exact h
  exact ⟨quantSourcePairLabel w.1 w.2 (g,w.2.2) ne,(quant_source_pair_label_carries _ _ _ _).1⟩

def quantSourceRepresentative (w : QuantSourceChoice P k s) : L :=
  Classical.choose (quant_source_choice_has_carrying_label w)
theorem quant_source_representative_carries (w : QuantSourceChoice P k s) :
    quantSourceCarries (quantSourceRepresentative w) w :=
  Classical.choose_spec (quant_source_choice_has_carrying_label w)

def quantGroupEval (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ) (q : X) (g : QuantGroup) : ℂ :=
  ∑ i : O,quantSourceEval z (quantSourceRepresentative (q,(g,i))) (quantSourceSingleVec x u (q,(g,i)))

theorem quant_source_group_sum_U_bound (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ) (q : X) (g : QuantGroup) :
    ‖quantGroupEval x u z q g‖ ≤ (Fintype.card O:ℝ)*Real.sqrt (form (quantSourceU x u) z z).re := by
  apply slot_norm_sum_cap
  intro i
  exact quant_source_U_controls_any_carried_evaluation x u z (.inl (q,(g,i))) _
    (quant_source_representative_carries _)

theorem quant_source_eval_sum_other_group (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ)
    (w : QuantSourceChoice P k s) (q : X) (g : QuantGroup) (ne : w.2.1≠g) (l : L) :
    (∑ j : O,quantSourceEval z l (quantSourceDoubleVec x u w (q,(g,j))))=
      quantSourceEval z l (quantSourceSingleVec x u w)-quantSourceEval z l (quantSourceDefectVec x u w q g) := by
  have eq : (∑ j : O,quantSourceDoubleVec x u w (q,(g,j)))=
      quantSourceSingleVec x u w-quantSourceDefectVec x u w q g := by
    rw [Fintype.sum_prod_type]
    exact quant_source_sum_out_other_group x u w q g ne
  unfold quantSourceEval
  rw [←slotEvaluation_sum,eq,slotEvaluation_sub_vec]

theorem quant_source_group_pair_eval_close (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ)
    (q : X) (g t : QuantGroup) (ne : g≠t) :
    let C (i : O) := (q,(g,i))
    let E (j : O) := (q,(t,j))
    let all (i j : O) := quantSourceEval z (quantSourcePairLabel q (C i).2 (E j).2 ne)
      (quantSourceDoubleVec x u (C i) (E j))
    ‖(∑ i,∑ j,all i j)-quantGroupEval x u z q g‖≤
      ((Fintype.card O:ℝ)^2+Fintype.card O)*Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re := by
  dsimp only
  let C (i : O) : QuantSourceChoice P k s := (q,(g,i))
  let E (j : O) : QuantSourceChoice P k s := (q,(t,j))
  let L₀ (i j : O) := quantSourcePairLabel q (C i).2 (E j).2 ne
  let B₀ := Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re
  let W (i j : O) := quantSourceDoubleVec x u (C i) (E j)
  let F (i j : O) := quantSourceEval z (L₀ i j) (W i j)
  let G (i j : O) := quantSourceEval z (quantSourceRepresentative (C i)) (W i j)
  let H (i : O) := quantSourceEval z (quantSourceRepresentative (C i))
    (quantSourceDefectVec x u (C i) q t)
  classical
  have sw (i j : O) : ‖F i j-G i j‖≤B₀ := by
    have h : (L₀ i j).1=(quantSourceRepresentative (C i)).1 ∧
        quantSourceCarriesFilled (L₀ i j) (.inr ⟨(C i,E j),ne⟩) ∧
        quantSourceCarriesFilled (quantSourceRepresentative (C i)) (.inr ⟨(C i,E j),ne⟩) :=
      ⟨(quant_source_representative_carries (C i)).1.symm,
        Or.inl (quant_source_pair_label_carries _ _ _ ne).1,
        Or.inl (quant_source_representative_carries (C i))⟩
    exact quant_source_D0_controls_any_same_test_switch x u z (.inr ⟨(C i,E j),ne⟩)
      (L₀ i j) (quantSourceRepresentative (C i)) h
  have er (i : O) : ‖H i‖≤B₀ :=
    quant_source_E_controls_any_actual_defect_evaluation x u z (C i) _ q t
      ⟨quant_source_representative_carries (C i),ne⟩
  have eq : (∑ i,∑ j,G i j)=quantGroupEval x u z q g-∑ i,H i := by
    rw [quantGroupEval,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _=>quant_source_eval_sum_other_group x u z (C i) q t ne _)
  have s₁ := slot_norm_sum_cap (fun a : O×O=> F a.1 a.2-G a.1 a.2) B₀
    (fun a=>sw a.1 a.2)
  rw [Fintype.sum_prod_type,show Fintype.card (O×O)=Fintype.card O*Fintype.card O from Fintype.card_prod _ _] at s₁
  simp only [Finset.sum_sub_distrib,Nat.cast_mul] at s₁
  have s₂ := slot_norm_sum_cap H B₀ er
  change ‖(∑ i,∑ j,F i j)-quantGroupEval x u z q g‖≤_
  have endE : (∑ i,∑ j,F i j)-quantGroupEval x u z q g=
      ((∑ i,∑ j,F i j)-(∑ i,∑ j,G i j))-(∑ i,H i) := by rw [eq]; ring
  rw [endE]
  exact (norm_sub_le _ _).trans (by nlinarith only [s₁,s₂])

def quantSourceGroupPairEval (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ)
    (q : X) (g t : QuantGroup) (ne : g≠t) : ℂ :=
  ∑ i : O,∑ j : O,quantSourceEval z (quantSourcePairLabel q (g,i) (t,j) ne)
    (quantSourceDoubleVec x u (q,(g,i)) (q,(t,j)))

theorem quant_source_group_pair_reverse_cost (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ)
    (q : X) (g t : QuantGroup) (ne : g≠t) :
    ‖quantSourceGroupPairEval x u z q g t ne-quantSourceGroupPairEval x u z q t g ne.symm‖≤
      (Fintype.card O:ℝ)^2*Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re := by
  let F (i j : O) := quantSourceEval z (quantSourcePairLabel q (g,i) (t,j) ne)
    (quantSourceDoubleVec x u (q,(g,i)) (q,(t,j)))
  let G (i j : O) := quantSourceEval z (quantSourcePairLabel q (t,j) (g,i) ne.symm)
    (quantSourceDoubleVec x u (q,(t,j)) (q,(g,i)))
  let B₀ := Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re
  have each (i j : O) : ‖F i j-G i j‖≤B₀ := by
    let a := quantSourcePairLabel q (g,i) (t,j) ne
    let b := quantSourcePairLabel q (t,j) (g,i) ne.symm
    let W : QuantSourceFilled P k s := .inr ⟨((q,(g,i)),(q,(t,j))),ne⟩
    have w : quantSourceDoubleVec x u (q,(t,j)) (q,(g,i))=
        quantSourceDoubleVec x u (q,(g,i)) (q,(t,j)) := by
      unfold quantSourceDoubleVec
      rw [quant_double_word_swap x u q q (t,j) (g,i) ne.symm]
    have h : a.1=b.1 ∧ quantSourceCarriesFilled a W ∧ quantSourceCarriesFilled b W :=
      ⟨rfl,Or.inl (quant_source_pair_label_carries _ _ _ _).1,
        Or.inl (quant_source_pair_label_carries _ _ _ _).2⟩
    change ‖quantSourceEval z a _-quantSourceEval z b (quantSourceDoubleVec x u (q,(t,j)) (q,(g,i)))‖≤B₀
    rw [w]
    exact quant_source_D0_controls_any_same_test_switch x u z W a b h
  have H := slot_norm_sum_cap (fun p : O×O=>F p.1 p.2-G p.1 p.2) B₀ (fun p=>each p.1 p.2)
  rw [Fintype.sum_prod_type,show Fintype.card (O×O)=Fintype.card O*Fintype.card O from Fintype.card_prod _ _] at H
  simp only [Finset.sum_sub_distrib,Nat.cast_mul] at H
  have a : quantSourceGroupPairEval x u z q g t ne=∑ i,∑ j,F i j := rfl
  have b : quantSourceGroupPairEval x u z q t g ne.symm=∑ i,∑ j,G i j := Finset.sum_comm
  rw [a,b]
  simpa only [pow_two] using H

theorem quant_source_actual_group_alignment (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ)
    (q : X) (g t : QuantGroup) :
    ‖quantGroupEval x u z q g-quantGroupEval x u z q t‖≤
      ((3:ℝ)*(Fintype.card O:ℝ)^2+2*Fintype.card O)*
        Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re := by
  by_cases gt : g=t
  · subst t
    simp
    positivity
  let T := quantSourceGroupPairEval x u z q g t gt
  let R := quantSourceGroupPairEval x u z q t g (Ne.symm gt)
  let A := quantGroupEval x u z q g
  let B := quantGroupEval x u z q t
  have h₁ := quant_source_group_pair_eval_close x u z q g t gt
  have h₂ := quant_source_group_pair_eval_close x u z q t g (Ne.symm gt)
  have h₃ := quant_source_group_pair_reverse_cost x u z q g t gt
  change ‖T-A‖≤_ at h₁
  change ‖R-B‖≤_ at h₂
  change ‖T-R‖≤_ at h₃
  have e : A-B=(-(T-A)+(T-R))+(R-B) := by ring
  change ‖A-B‖≤_
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl |>.trans ?_)
  rw [norm_neg]
  nlinarith only [h₁,h₂,h₃]

#print axioms quant_source_actual_group_alignment
#print axioms quant_source_group_sum_U_bound
#print axioms quant_source_group_pair_eval_close
end
end LeanSuite.PPTSlot

