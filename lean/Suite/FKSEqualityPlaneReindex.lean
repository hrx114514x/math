import Suite.FKSEqualityBoundaryPlane

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F] [Fintype V] [Fintype E] [Fintype F]

/-- Plane incidence is invariant under a genuine bijection of its line
    labels; point rows and their weighted loads are transported exactly. -/
def SupportedPlane.reindex (ed : E → Finset V) (x : E → ℝ) (P : SupportedPlane ed x)
    (e : F ≃ E) :
    SupportedPlane (ed ∘ e) (x ∘ e) := by
  classical
  have AU : usedVertices (ed ∘ e) = usedVertices ed := by
    ext v
    simp only [usedVertices,Finset.mem_biUnion,Finset.mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨f,hf⟩
      exact ⟨e f,hf⟩
    · rintro ⟨g,hg⟩
      exact ⟨e.symm g,by simpa only [e.apply_symm_apply]⟩
  have HS (q : E → ℝ) (v : V) :
      (∑ f ∈ vertexRow (ed ∘ e) v,q (e f)) = ∑ g∈vertexRow ed v,q g := by
    simp only [vertexRow,Finset.sum_filter,Function.comp_apply]
    exact Fintype.sum_equiv e _ _ (fun f => rfl)
  refine ⟨P.k,P.two_le,fun f => P.rank_exact (e f),fun f => P.weight_exact (e f),
    (Fintype.card_congr e).trans P.label_count,AU.symm ▸ P.point_count,
    fun i j hij => P.line_intersection (e i) (e j) (e.injective.ne hij),?_,?_⟩
  · intro v hv
    rw [AU] at hv
    have H := P.tight_points v hv
    constructor
    · have HA := HS (fun _ => 1) v
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_inj,H.1] using HA
    · change (∑ f∈vertexRow (ed ∘ e) v,x (e f))=1
      rw [HS]
      exact H.2
  · intro v w hv hw hvw
    rw [AU] at hv hw
    obtain ⟨g,hg,hG⟩ := P.unique_line v w hv hw hvw
    refine ⟨e.symm g,by simpa only [Function.comp_apply,e.apply_symm_apply] using hg,fun f hf => ?_⟩
    apply e.injective
    rw [e.apply_symm_apply]
    exact hG (e f) hf

#print axioms SupportedPlane.reindex
end
end FKS
