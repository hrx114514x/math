import Suite.PPTV24QuantLocalSwitchGram
import Suite.PPTV24QuantCrossError
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section

def quantListGram {E T : Type} [Fintype T] (x : T→E→ℂ) : Matrix E E ℂ :=
  ∑ t,pairOuter (x t) (x t)

theorem quantListGram_form {E T : Type} [Fintype E] [Fintype T]
    (x : T→E→ℂ) (z : E→ℂ) :
    (form (quantListGram x) z z).re=∑ t,‖slotEvaluation z (x t)‖^2 := by
  simp [quantListGram,slotForm_sum,Complex.re_sum,slotForm_projector_real]

def quantListedCap {E T : Type} [Fintype E] [Fintype T] (x : T→E→ℂ) (z : E→ℂ) : ℝ :=
  Real.sqrt (form (quantListGram x) z z).re

theorem quantListedCap_bound {E T : Type} [Fintype E] [Fintype T] (x : T→E→ℂ) (z : E→ℂ)
    (v : E→ℂ) (h : v∈Set.range x) :
    ‖slotEvaluation z v‖≤quantListedCap x z := by
  obtain ⟨t,rfl⟩ := h
  apply slot_pythagorean_bound (fun t=>slotEvaluation z (x t)) t _
    (Real.sqrt_nonneg _)
  rw [quantListGram_form,Real.sq_sqrt (Finset.sum_nonneg (fun i _=>sq_nonneg _))]

/-- One actual cross orientation of the quantitative source: two double-word
evaluations are switched to carrying labels. Their differences must occur in
the listed D₀/E projectors, and their magnitudes in the listed U projectors.
The resulting error is bounded by A_z B_z, with no B_z² term. -/
theorem quantListedCrossSos {I J K L E TU TB : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype E] [Fintype TU] [Fintype TB]
    (z : E→ℂ) (U : TU→E→ℂ) (B : TB→E→ℂ)
    (α β : ((I×J)×(K×L))→E→ℂ) (a : I→K→E→ℂ) (b : J→L→E→ℂ)
    (huA : ∀ p : (I×J)×(K×L), a p.1.1 p.2.1∈Set.range U)
    (huB : ∀ p, β p∈Set.range U)
    (hbA : ∀ p : (I×J)×(K×L), α p-a p.1.1 p.2.1∈Set.range B)
    (hbB : ∀ p : (I×J)×(K×L), β p-b p.1.2 p.2.2∈Set.range B) :
    ‖(∑ p,slotEvaluation z (α p)*star (slotEvaluation z (β p)))-
      (∑ i,∑ k,slotEvaluation z (a i k))*star (∑ j,∑ l,slotEvaluation z (b j l))‖ ≤
      (Fintype.card ((I×J)×(K×L)):ℝ)*(2*quantListedCap U z*quantListedCap B z) := by
  apply quantitative_cross_error
    (fun p=>slotEvaluation z (α p)) (fun p=>slotEvaluation z (β p))
    (fun i k=>slotEvaluation z (a i k)) (fun j l=>slotEvaluation z (b j l))
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _
  · intro p
    exact quantListedCap_bound U z _ (huA p)
  · intro p
    exact quantListedCap_bound U z _ (huB p)
  · intro p
    rw [←slotEvaluation_sub_vec]
    exact quantListedCap_bound B z _ (hbA p)
  · intro p
    rw [←slotEvaluation_sub_vec]
    exact quantListedCap_bound B z _ (hbB p)

#print axioms quantListedCrossSos
end
end LeanSuite.PPTSlot
