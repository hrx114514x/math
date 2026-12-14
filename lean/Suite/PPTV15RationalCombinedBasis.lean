import Suite.PPTV15RationalRestoredGeometry

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

theorem rational_column_span_finite_iSup (U : I→Submodule ℂ (D→ℂ))
    (hU : ∀ i,RationalColumnSpan (U i)) : RationalColumnSpan (⨆ i,U i) := by
  classical
  have h (s : Finset I) : RationalColumnSpan (⨆ i∈s,U i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (rational_column_span_bot (D:=D))
    | insert a s ha ih =>
      rw [Finset.iSup_insert]
      exact rational_column_span_sup _ _ (hU a) ih
  simpa using h Finset.univ

theorem rational_column_span_independent_basis (U : Submodule ℂ (D→ℂ)) (hU : RationalColumnSpan U) :
    ∃ n : ℕ, ∃ E : Matrix D (Fin n) ℚ,
      Function.Injective (fun z : Fin n→ℚ => E*ᵥz) ∧
      ∀ v, v∈U ↔ ∃ z, cplxRatBasis E*ᵥz=v := by
  obtain ⟨n,E,hE⟩ := hU
  obtain ⟨k,B,hi,hB⟩ := rational_span_select_basis E
  exact ⟨k,B,hi,fun v => (hE v).trans (hB v)⟩

#print axioms rational_column_span_finite_iSup
#print axioms rational_column_span_independent_basis
end
end LeanSuite.PPTSlot
