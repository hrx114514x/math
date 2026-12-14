import Suite.PPTV24QuantSourceActualCost
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (form)
noncomputable section
variable {A P : Type} {k s : ℕ} [Fintype A]
local notation "X" => QuantTestAssignment P k
local notation "I" => QuantSlot k
local notation "O" => QuantChoice k s

theorem quant_source_tensor_cost_at_most_two_marks (W : Matrix A A ℂ)
    (pW : W.PosSemidef) (w : I→A→ℂ) (b : Finset I) (bc : b.card≤2) (K : ℝ) (K1 : 1≤K)
    (h : ∀ i,(form W (w i) (w i)).re≤K)
    (h0 : ∀ i,i∉b→(form W (w i) (w i)).re≤1) :
    (form (tensorProductMatrix (fun _ : I=>W)) (tensorProductVec w) (tensorProductVec w)).re≤K^2 := by
  have B := quantCost_ordinary_and_defect W pW w b ∅ (by simp) 1 K
    zero_le_one (zero_le_one.trans K1) (fun i _=>h i) (by simp) (fun i ni _=>h0 i ni)
  rw [Finset.card_empty,pow_zero,mul_one] at B
  exact B.trans (pow_le_pow_right₀ K1 bc)

theorem quant_source_filled_squared_cost_actual (W : Matrix A A ℂ) (pW : W.PosSemidef)
    (x : A→ℂ) (u : P→Fin s→A→ℂ) (e K : ℝ) (e1 : e≤1) (K1 : 1≤K)
    (ax : (form W x x).re≤1)
    (err : ∀ p,(form W (quantTestDefect x u p) (quantTestDefect x u p)).re≤e)
    (arb : ∀ p j,(form W (u p j) (u p j)).re≤K)
    (f : QuantSourceFilled P k s) :
    (form (tensorProductMatrix (fun _ : I=>W)) (quantSourceFilledVec x u f)
      (quantSourceFilledVec x u f)).re≤K^2 := by
  classical
  cases f with
  | inl a =>
      exact quant_source_tensor_cost_at_most_two_marks W pW _ {quantChoiceSlot a.2}
        (by simp) K K1
        (quant_source_choice_cost_any W x u e K e1 K1 ax err arb a.1 a.2)
        (fun r n=>quant_source_choice_cost_off_mark W x u e e1 ax err a.1 a.2 r
          (fun eq=>n (Finset.mem_singleton.mpr eq)))
  | inr a =>
      apply quant_source_tensor_cost_at_most_two_marks W pW _
        {quantChoiceSlot a.1.1.2,quantChoiceSlot a.1.2.2}
      · exact (Finset.card_insert_le _ _).trans (by simp)
      · exact K1
      · intro r
        by_cases h : r.1=a.1.1.2.1
        · simpa [quantPairChoiceWord,h] using
            quant_source_choice_cost_any W x u e K e1 K1 ax err arb a.1.1.1 a.1.1.2 r
        · simpa [quantPairChoiceWord,h] using
            quant_source_choice_cost_any W x u e K e1 K1 ax err arb a.1.2.1 a.1.2.2 r
      · intro r hr
        have h1 : r≠quantChoiceSlot a.1.1.2 := fun ee=>hr (Finset.mem_insert.mpr (Or.inl ee))
        have h2 : r≠quantChoiceSlot a.1.2.2 := fun ee=>hr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ee)))
        by_cases h : r.1=a.1.1.2.1
        · simpa [quantPairChoiceWord,h] using
            quant_source_choice_cost_off_mark W x u e e1 ax err a.1.1.1 a.1.1.2 r h1
        · simpa [quantPairChoiceWord,h] using
            quant_source_choice_cost_off_mark W x u e e1 ax err a.1.2.1 a.1.2.2 r h2

#print axioms quant_source_filled_squared_cost_actual
end
end LeanSuite.PPTSlot

