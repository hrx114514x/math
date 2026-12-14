import Suite.FKSSamplingPlaneActive
import Mathlib.Combinatorics.Hall.Finite

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Hall matching is available on the actual tight-row incidence
support, since any subset of the independent columns is confined
to its own union of incident tight rows. -/
theorem gain_actual_tight_representatives (ed : E→Finset V) (x : E→ℝ)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e) :
    ∃ r : E→V, Function.Injective r ∧ ∀ e,
      r e ∈ ed e ∧ MatroidBounds.rankLoad x (vertexRow ed (r e))=1 := by
  classical
  let R := activePlaneRow ed x
  letI : Fintype R := by unfold R activePlaneRow; infer_instance
  let W (e : E) := (Finset.univ : Finset R).filter (fun v=>v.val∈ed e)
  let A (e : E) (v : R) := incidence ed v.val e
  have hI : LinearIndependent ℝ A := feasible_active_columns_independent ed x hx hxp
  have hN (S : Finset E) : S.card≤(S.biUnion W).card := by
    apply confined_columns_card_le A S (S.biUnion W) hI
    intro e he v hv
    have hv' : v.val∉ed e := fun H=>hv (Finset.mem_biUnion.mpr
      ⟨e,he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩⟩)
    simp [A,incidence,hv']
  obtain ⟨w,hw,hwW⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' W).mp hN
  exact ⟨fun e=>(w e).val,Subtype.val_injective.comp hw,fun e=>
    ⟨(Finset.mem_filter.mp (hwW e)).2,(w e).property⟩⟩

/-- Every literal plane exhausts exactly its representatives,
and has no outgoing arc to an outside label of the support. -/
theorem gain_plane_representatives_exhaust (ed : E→Finset V) (S : Finset E)
    (k : ℕ) (P : SupportedPlane (fun e : ↥S=>ed e.val) (fun _=>1/(k:ℝ)))
    (r : E→V) (hi : Function.Injective r) (hr : ∀ e,r e∈ed e) :
    S.image r=planeGround ed S ∧ ∀ e∈S, ∀ f,r f∈ed e→f∈S := by
  classical
  have hS : S.image r⊆planeGround ed S := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_biUnion.mpr ⟨e,he,hr e⟩
  have hCard : S.card=(planeGround ed S).card := by
    rw [planeGround_eq_usedVertices,← Fintype.card_coe]
    exact P.label_count.trans P.point_count.symm
  have hEq : S.image r=planeGround ed S :=
    Finset.eq_of_subset_of_card_le hS (by rw [Finset.card_image_of_injective _ hi,hCard])
  refine ⟨hEq,?_⟩
  intro e he f hf
  have H : r f∈planeGround ed S := Finset.mem_biUnion.mpr ⟨e,he,hf⟩
  rw [← hEq] at H
  obtain ⟨z,hz,hzEq⟩ := Finset.mem_image.mp H
  exact hi hzEq ▸ hz

#print axioms gain_actual_tight_representatives
#print axioms gain_plane_representatives_exhaust
end
end FKS
