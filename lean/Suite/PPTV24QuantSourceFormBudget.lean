import Suite.PPTV24QuantSourceArrays
import Suite.PPTV24QuantLocalSwitchGram
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Classical
open LeanSuite.GlueV10 (form)
noncomputable section
set_option maxHeartbeats 1600000
variable {A P : Type} {k s : ℕ} [Fintype A] [Fintype P]
local notation "L" => QuantNewLabel P k s
local notation "D" => (QuantSlot k→A)
local notation "M" => Matrix (L×D) (L×D) ℂ

def quantSourceEval (z : L×D→ℂ) (l : L) (w : D→ℂ) : ℂ :=
  slotEvaluation (fun d=>z (l,d)) w

theorem quant_source_basis_evaluation [DecidableEq L] (z : L×D→ℂ) (l : L) (w : D→ℂ) :
    slotEvaluation z (prodVec (quantSourceBasis l) w)=quantSourceEval z l w := by
  unfold slotEvaluation quantSourceEval dotProduct
  rw [Fintype.sum_prod_type]
  have H (m : L) : (∑ d,star (z (m,d)) * prodVec (quantSourceBasis l) w (m,d))=
    if m=l then ∑ d,star (z (l,d))*w d else 0 := by
    by_cases e : m=l
    · subst m; simp [prodVec,quantSourceBasis,Pi.single_apply]
    · simp [prodVec,quantSourceBasis,Pi.single_apply,e]
  simp only [Pi.star_apply,H,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

theorem quant_source_basis_difference_evaluation [DecidableEq L] (z : L×D→ℂ) (l l' : L) (w : D→ℂ) :
    slotEvaluation z (prodVec (quantSourceBasis l-quantSourceBasis l') w)=
      quantSourceEval z l w-quantSourceEval z l' w := by
  have eq : prodVec (quantSourceBasis l-quantSourceBasis l') w=
      prodVec (quantSourceBasis l) w-prodVec (quantSourceBasis l') w := by
    funext a; simp [prodVec,sub_mul]
  rw [eq,slotEvaluation_sub_vec,quant_source_basis_evaluation,quant_source_basis_evaluation]

theorem quant_source_U_form_exact (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ) :
    (form (quantSourceU x u) z z).re=
      ∑ w : QuantSourceFilled P k s, ∑ l : L,
        if quantSourceCarriesFilled l w then ‖quantSourceEval z l (quantSourceFilledVec x u w)‖^2 else 0 := by
  classical
  unfold quantSourceU
  simp only [slotForm_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro l hl
  split_ifs
  · rw [quantSourceGram,slotForm_projector_real,quant_source_basis_evaluation]
  · simp [form]

theorem quant_source_D0_form_exact (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ) :
    (form (quantSourceD0 x u) z z).re=
      ∑ w : QuantSourceFilled P k s, ∑ l : L, ∑ l' : L,
       if l.1=l'.1 ∧ quantSourceCarriesFilled l w ∧ quantSourceCarriesFilled l' w then
         ‖quantSourceEval z l (quantSourceFilledVec x u w) -
            quantSourceEval z l' (quantSourceFilledVec x u w)‖^2 else 0 := by
  classical
  unfold quantSourceD0
  simp only [slotForm_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro l' hl'
  split_ifs
  · rw [quantSourceGram,slotForm_projector_real,quant_source_basis_difference_evaluation]
  · simp [form]

theorem quant_source_E_form_exact (x : A→ℂ) (u : P→Fin s→A→ℂ) (z : L×D→ℂ) :
    (form (quantSourceE x u) z z).re=
      ∑ w : QuantSourceChoice P k s, ∑ l : L, ∑ o : QuantTestAssignment P k, ∑ g : QuantGroup,
        if quantSourceCarries l w ∧ w.2.1≠g then
          ‖quantSourceEval z l (quantSourceDefectVec x u w o g)‖^2 else 0 := by
  classical
  unfold quantSourceE
  simp only [slotForm_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro o ho
  apply Finset.sum_congr rfl
  intro g hg
  split_ifs
  · rw [quantSourceGram,slotForm_projector_real,quant_source_basis_evaluation]
  · simp [form]

theorem quant_source_U_controls_any_carried_evaluation (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (z : L×D→ℂ) (w : QuantSourceFilled P k s) (l : L) (h : quantSourceCarriesFilled l w) :
    ‖quantSourceEval z l (quantSourceFilledVec x u w)‖≤Real.sqrt (form (quantSourceU x u) z z).re := by
  classical
  apply Real.le_sqrt_of_sq_le
  rw [quant_source_U_form_exact]
  let F (w : QuantSourceFilled P k s) (l : L) :=
    if quantSourceCarriesFilled l w then ‖quantSourceEval z l (quantSourceFilledVec x u w)‖^2 else 0
  have n (w : QuantSourceFilled P k s) (l : L) : 0≤F w l := by unfold F; split_ifs <;> positivity
  have inner : F w l≤∑ j,F w j := Finset.single_le_sum (fun j _=>n w j) (Finset.mem_univ _)
  have outer : (∑ j,F w j)≤∑ t,∑ j,F t j :=
    Finset.single_le_sum (fun t _=>Finset.sum_nonneg (fun j _=>n t j)) (Finset.mem_univ _)
  have e : F w l=‖quantSourceEval z l (quantSourceFilledVec x u w)‖^2 := by simp [F,h]
  rw [←e]
  exact inner.trans outer

theorem quant_source_D0_controls_any_same_test_switch (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (z : L×D→ℂ) (w : QuantSourceFilled P k s) (l l' : L)
    (h : l.1=l'.1 ∧ quantSourceCarriesFilled l w ∧ quantSourceCarriesFilled l' w) :
    ‖quantSourceEval z l (quantSourceFilledVec x u w)-
      quantSourceEval z l' (quantSourceFilledVec x u w)‖≤
        Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re := by
  classical
  apply Real.le_sqrt_of_sq_le
  rw [slotForm_add,Complex.add_re,quant_source_D0_form_exact]
  let F (w : QuantSourceFilled P k s) (l l' : L) :=
    if l.1=l'.1 ∧ quantSourceCarriesFilled l w ∧ quantSourceCarriesFilled l' w then
      ‖quantSourceEval z l (quantSourceFilledVec x u w)-
        quantSourceEval z l' (quantSourceFilledVec x u w)‖^2 else 0
  have n (w : QuantSourceFilled P k s) (l l' : L) : 0≤F w l l' := by unfold F; split_ifs <;> positivity
  have f' : F w l l'≤∑ j,F w l j := Finset.single_le_sum (fun j _=>n w l j) (Finset.mem_univ _)
  have f'' : (∑ j,F w l j)≤∑ i,∑ j,F w i j :=
    Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun j _=>n w i j)) (Finset.mem_univ _)
  have f''' : (∑ i,∑ j,F w i j)≤∑ t,∑ i,∑ j,F t i j :=
    Finset.single_le_sum (fun t _=>Finset.sum_nonneg (fun i _=>Finset.sum_nonneg
      (fun j _=>n t i j))) (Finset.mem_univ _)
  have e : F w l l'=‖quantSourceEval z l (quantSourceFilledVec x u w)-
      quantSourceEval z l' (quantSourceFilledVec x u w)‖^2 := by simp [F,h]
  have z0 : 0≤(form (quantSourceE x u) z z).re :=
    (Complex.nonneg_iff.mp ((quant_source_gram_arrays_pos (k:=k) x u).2.2.2 z)).1
  rw [←e]
  exact (f'.trans (f''.trans f''')).trans (by
    change (∑ t,∑ i,∑ j,F t i j)≤(∑ t,∑ i,∑ j,F t i j)+(form (quantSourceE x u) z z).re
    exact le_add_of_nonneg_right z0)

theorem quant_source_E_controls_any_actual_defect_evaluation (x : A→ℂ) (u : P→Fin s→A→ℂ)
    (z : L×D→ℂ) (w : QuantSourceChoice P k s) (l : L) (o : QuantTestAssignment P k) (g : QuantGroup)
    (h : quantSourceCarries l w ∧ w.2.1≠g) :
    ‖quantSourceEval z l (quantSourceDefectVec x u w o g)‖≤
      Real.sqrt (form (quantSourceD0 x u+quantSourceE x u) z z).re := by
  classical
  apply Real.le_sqrt_of_sq_le
  rw [slotForm_add,Complex.add_re,quant_source_E_form_exact]
  let F (w : QuantSourceChoice P k s) (l : L) (o : QuantTestAssignment P k) (g : QuantGroup) :=
    if quantSourceCarries l w ∧ w.2.1≠g then ‖quantSourceEval z l (quantSourceDefectVec x u w o g)‖^2 else 0
  have n (w : QuantSourceChoice P k s) (l : L) (o : QuantTestAssignment P k) (g : QuantGroup) :
      0≤F w l o g := by unfold F; split_ifs <;> positivity
  have l₁ : F w l o g≤∑ i,F w l o i := Finset.single_le_sum (fun i _=>n w l o i) (Finset.mem_univ _)
  have l₂ : (∑ i,F w l o i)≤∑ j,∑ i,F w l j i :=
    Finset.single_le_sum (fun j _=>Finset.sum_nonneg (fun i _=>n w l j i)) (Finset.mem_univ _)
  have l₃ : (∑ j,∑ i,F w l j i)≤∑ b,∑ j,∑ i,F w b j i :=
    Finset.single_le_sum (fun b _=>Finset.sum_nonneg (fun j _=>Finset.sum_nonneg
      (fun i _=>n w b j i))) (Finset.mem_univ _)
  have l₄ : (∑ b,∑ j,∑ i,F w b j i)≤∑ a,∑ b,∑ j,∑ i,F a b j i :=
    Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun b _=>Finset.sum_nonneg
      (fun j _=>Finset.sum_nonneg (fun i _=>n a b j i)))) (Finset.mem_univ _)
  have e : F w l o g=‖quantSourceEval z l (quantSourceDefectVec x u w o g)‖^2 := by simp [F,h]
  have z0 : 0≤(form (quantSourceD0 x u) z z).re :=
    (Complex.nonneg_iff.mp ((quant_source_gram_arrays_pos (k:=k) x u).2.1.2 z)).1
  rw [←e]
  exact (l₁.trans (l₂.trans (l₃.trans l₄))).trans (by
    change (∑ a,∑ b,∑ j,∑ i,F a b j i)≤(form (quantSourceD0 x u) z z).re+(∑ a,∑ b,∑ j,∑ i,F a b j i)
    exact le_add_of_nonneg_left z0)

#print axioms quant_source_D0_controls_any_same_test_switch
#print axioms quant_source_E_controls_any_actual_defect_evaluation
#print axioms quant_source_U_form_exact
#print axioms quant_source_D0_form_exact
#print axioms quant_source_E_form_exact
#print axioms quant_source_U_controls_any_carried_evaluation
end
end LeanSuite.PPTSlot

