import Suite.PPTProductZerosComplexSymmetricInclusion

namespace LeanSuite.PPTSlot
open Finset Matrix
open scoped Matrix BigOperators

/-- The tuple histogram is a complete invariant of coordinate
permutation, proved by matching each actual coordinate fiber. -/
theorem pencil_symmetric_counts_same_orbit {j : ℕ} {u v : Fin j→Fin 3}
    (H : pencilInputPowersCounts u=pencilInputPowersCounts v) :
    ∃ σ : Equiv.Perm (Fin j), u ∘ σ=v := by
  classical
  have C (a : Fin 3) : Fintype.card {i // v i=a}=Fintype.card {i // u i=a} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact (congrFun H a).symm
  let e (a : Fin 3) : {i // v i=a}≃{i // u i=a} := Fintype.equivOfCardEq (C a)
  let σ : Equiv.Perm (Fin j) :=
    (Equiv.sigmaFiberEquiv v).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv u))
  refine ⟨σ,?_⟩
  funext i
  let z := (Equiv.sigmaFiberEquiv v).symm i
  have Z : (Equiv.sigmaFiberEquiv v) z=i := (Equiv.sigmaFiberEquiv v).apply_symm_apply i
  have Zi : z.1=v i := z.2.property.symm.trans (congrArg v Z)
  change u (↑(e z.1 z.2))=v i
  exact (e z.1 z.2).property.trans Zi

/-- Every actual permutation-invariant amplitude has symmetric-power
coordinates in the real normalized orbit columns used by the pencil. -/
theorem pencil_input_symmetric_invariant_span (j : ℕ) (f : (Fin j→Fin 3)→ℂ)
    (sym : ∀ (u : Fin j→Fin 3) (σ : Equiv.Perm (Fin j)),f (u ∘ σ)=f u) :
    pencilInputSymInclusionC j *ᵥ pencilInputSymCoordinates j f=f := by
  apply pencil_input_symmetric_span
  intro u v eq
  obtain ⟨σ,E⟩ := pencil_symmetric_counts_same_orbit eq
  simpa only [E] using (sym u σ).symm

end LeanSuite.PPTSlot
#print axioms LeanSuite.PPTSlot.pencil_symmetric_counts_same_orbit
#print axioms LeanSuite.PPTSlot.pencil_input_symmetric_invariant_span
