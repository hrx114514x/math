import Suite.PPTV15TestPolarization

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {Q R F A : Type} [Fintype Q] [Fintype R] [Fintype F] [Fintype A]
variable [DecidableEq Q] [DecidableEq R] [DecidableEq F] [Nonempty F]
local notation "D" => R → A
local notation "W" => D → ℂ
local notation "L" => Q × R × R × F × F

def fullMarkedSpace (α : A→ℂ) (r : R) (U : Submodule ℂ (A→ℂ)) : Submodule ℂ W :=
  Submodule.span ℂ ({w | ∃ v∈U, w=wordReplace α r v} ∪
    {w | ∃ v∈U, ∃ t : R, ∃ b : A→ℂ, r≠t ∧ w=wordDouble α r t v b})

theorem markedLine_le_fullMarkedSpace (α : A→ℂ) (r : R)
    (U : Submodule ℂ (A→ℂ)) (v : A→ℂ) (hv : v∈U) :
    markedLine α r v ≤ fullMarkedSpace α r U := by
  apply Submodule.span_le.mpr
  rintro w (e|e)
  · have ee : w = wordReplace α r v := e
    exact Submodule.subset_span (Or.inl ⟨v,hv,ee⟩)
  · obtain ⟨t,b,h,hb⟩ := e
    exact Submodule.subset_span (Or.inr ⟨v,hv,t,b,h,hb⟩)

def fullTestSpace (α : A→ℂ) (S : Q→Finset R) (U : Q→R→F→Submodule ℂ (A→ℂ)) (p : L) :
    Submodule ℂ W :=
  if p.2.1∈S p.1 ∧ p.2.2.1∈S p.1 ∧ p.2.1≠p.2.2.1 then
    fullMarkedSpace α p.2.1 (U p.1 p.2.1 p.2.2.2.1) ⊔
      fullMarkedSpace α p.2.2.1 (U p.1 p.2.2.1 p.2.2.2.2)
  else ⊥

theorem actualTestSpace_le_fullTestSpace (α : A→ℂ) (S : Q→Finset R)
    (u : Q→R→F→A→ℂ) (U : Q→R→F→Submodule ℂ (A→ℂ))
    (h : ∀ q r i, u q r i∈U q r i) (p : L) :
    actualTestSpace α S u p ≤ fullTestSpace α S U p := by
  unfold actualTestSpace fullTestSpace
  split_ifs
  · exact sup_le_sup (markedLine_le_fullMarkedSpace _ _ _ _ (h _ _ _))
      (markedLine_le_fullMarkedSpace _ _ _ _ (h _ _ _))
  · exact le_rfl

/-- Crucially, the genuine designated spaces use the entire old label
subspaces U_i, rather than only the selected replacement vectors.
The true Gram kernel implies all agreements of the smaller proof. -/
theorem fullTest_kernel_agreement (α : A→ℂ) (S : Q→Finset R)
    (u : Q→R→F→A→ℂ) (U : Q→R→F→Submodule ℂ (A→ℂ))
    (h : ∀ q r i, u q r i∈U q r i) (z : L×D→ℂ)
    (hz : groupedGram (fun q p => fullTestSpace α S U (q,p)) *ᵥ z=0) :
    WithinTestAgreement (actualTestSpace α S u) z := by
  have hh := test_agreement_on_grouped_kernel (fullTestSpace α S U) z hz
  intro p q v e hp hq
  exact hh p q v e (actualTestSpace_le_fullTestSpace α S u U h p hp)
    (actualTestSpace_le_fullTestSpace α S u U h q hq)

#print axioms fullTest_kernel_agreement
end
end LeanSuite.PPTSlot
