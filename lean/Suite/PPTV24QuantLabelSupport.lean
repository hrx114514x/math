import Suite.PPTV24QuantMarkedKernel
import Suite.PPTV24QuantGramEntryTrace
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {L D I J : Type} [Fintype I] [Fintype J]
local notation "M" => Matrix (L×D) (L×D) ℂ
def isSupportedAtLabel (S : Submodule ℂ (D→ℂ)) (l : L) (C : M) : Prop :=
  ∀ q : L×D,(fun d=>C q (l,d))∈S

theorem quant_label_support_pairOuter (S : Submodule ℂ (D→ℂ)) (l : L)
    (v w : L×D→ℂ) (real : ∀ p,(w p).im=0)
    (h : (fun d=>w (l,d))∈S) : isSupportedAtLabel S l (pairOuter v w) := by
  intro q
  have e : (fun d => pairOuter v w q (l,d))=v q•(fun d=>w (l,d)) := by
    funext d
    have eq : star (w (l,d))=w (l,d) := Complex.conj_eq_iff_im.mpr (real _)
    change v q*star (w (l,d))=v q*w (l,d)
    rw [eq]
  rw [e]
  exact S.smul_mem _ h

theorem quant_label_support_add (S : Submodule ℂ (D→ℂ)) (l : L) (C E : M)
    (c : isSupportedAtLabel S l C) (e : isSupportedAtLabel S l E) :
    isSupportedAtLabel S l (C+E) := by
  intro q
  exact S.add_mem (c q) (e q)

theorem quant_label_support_smul (S : Submodule ℂ (D→ℂ)) (l : L) (C : M)
    (c : isSupportedAtLabel S l C) (s : ℂ) : isSupportedAtLabel S l (s•C) := by
  intro q
  exact S.smul_mem s (c q)

theorem quant_label_support_sum (S : Submodule ℂ (D→ℂ)) (l : L) (C : I→M)
    (h : ∀ i,isSupportedAtLabel S l (C i)) : isSupportedAtLabel S l (∑ i,C i) := by
  intro q
  have eq : (fun d=>(∑ i,C i) q (l,d))=∑ i,(fun d=>C i q (l,d)) := by
    funext d
    simp [Matrix.sum_apply,Finset.sum_apply]
  rw [eq]
  exact S.sum_mem (fun i _=>h i q)

theorem quant_label_support_full_completion (S : Submodule ℂ (D→ℂ)) (l : L)
    (L₁ L₂ : I→L×D→ℂ) (U : J→L×D→ℂ)
    (real₁ : ∀ i p,(L₁ i p).im=0) (real₂ : ∀ i p,(L₂ i p).im=0) (realU : ∀ j p,(U j p).im=0)
    (h₁ : ∀ i,(fun d=>L₁ i (l,d))∈S) (h₂ : ∀ i,(fun d=>L₂ i (l,d))∈S)
    (hU : ∀ j,(fun d=>U j (l,d))∈S) (u : ℂ) :
    isSupportedAtLabel S l ((∑ i,symmetricOuter (L₁ i) (L₂ i)) + u•quantListGram U) := by
  apply quant_label_support_add
  · apply quant_label_support_sum
    intro i
    unfold symmetricOuter
    apply quant_label_support_smul
    exact quant_label_support_add _ _ _ _
      (quant_label_support_pairOuter S l _ _ (real₂ i) (h₂ i))
      (quant_label_support_pairOuter S l _ _ (real₁ i) (h₁ i))
  · apply quant_label_support_smul
    exact quant_label_support_sum S l _ fun j=>quant_label_support_pairOuter S l _ _ (realU j) (hU j)

#print axioms quant_label_support_full_completion
end
end LeanSuite.PPTSlot
