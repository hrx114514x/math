import Suite.FKSGram
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

namespace FKS
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Dimension form of the manuscript's pseudo-forest estimate:
every subset of independent incidence columns covers at least as many
vertices as it has columns. No assumption about edge size is needed. -/
theorem independent_incidence_support_card (edges : E → Finset V) (s : Finset E)
    (h : LinearIndependent ℝ (fun e : E => fun v : V => incidence edges v e)) :
    s.card ≤ (s.biUnion edges).card := by
  let W := s.biUnion edges
  let inc (e : s) (v : W) := incidence edges v e
  let ext : (W → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun x v => if hv : v ∈ W then x ⟨v,hv⟩ else 0
      map_add' := by
        intro x y
        funext v
        by_cases hv : v ∈ W <;> simp [hv]
      map_smul' := by
        intro r x
        funext v
        by_cases hv : v ∈ W <;> simp [hv] }
  have H : LinearIndependent ℝ inc := by
    apply LinearIndependent.of_comp ext
    have hh := h.comp (fun e : s => (e : E)) Subtype.val_injective
    convert hh using 1
    funext e v
    by_cases hv : v ∈ W
    · simp [ext,inc,Function.comp_def,hv]
    · have he : v ∉ edges e := fun hp => hv (Finset.mem_biUnion.mpr ⟨e,e.property,hp⟩)
      simp [ext,inc,Function.comp_def,hv,incidence,he]
  have hi := H.fintype_card_le_finrank
  simpa only [Module.finrank_pi,Fintype.card_coe] using hi

#print axioms independent_incidence_support_card
end
end FKS
