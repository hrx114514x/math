import Suite.MatroidV10SparseCopyProjection
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E F V C : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F] [DecidableEq C]

/-- Objective transfer for the split copy instance. This isolates the
remaining sparse theorem application from the projection argument. -/
theorem sparse_copy_objective_transfer
    (r : C → Finset E → ℕ) (rc : C → Finset F → ℕ)
    (reserved : C) (retained : C → Prop) (hReserved : retained reserved)
    (π : F → E) (slot : C → F → V) (adj : C → E → V → Prop)
    (hc : ∀ c S,r c S≤S.card)
    (hLift : ∀ c,retained c → ∀ S, rc c S=r c (S.image π))
    (hResolved : ∀ c,¬retained c → ∀ S,rc c S=S.card →
      Set.InjOn (slot c) (↑S : Set F))
    (hAdj : ∀ c,¬retained c → ∀ f,adj c (π f) (slot c f))
    (hMatch : ∀ c,¬retained c → ∀ (S : Finset E) (a : E → Option V),
      Set.InjOn a (↑S : Set E) → (∀ e∈S,∃ v,a e=some v ∧ adj c e v) →
      r c S=S.card)
    (w : F → ℝ) (x q : E → ℝ) (β : ℝ)
    (hFiber : ∀ e,rankLoad w (Finset.univ.filter (fun f => π f=e))=x e)
    (hBound : ∃ S : Finset F,(∀ c,rc c S=S.card) ∧
      (∑ f : F,q (π f)*w f)≤β*rankLoad (fun f => q (π f)) S) :
    ∃ S : Finset E,(∀ c,r c S=S.card) ∧ (∑ e : E,q e*x e)≤β*rankLoad q S := by
  classical
  obtain ⟨S,hS,hQ⟩ := hBound
  rw [sparse_copy_fractional_objective π x q w hFiber] at hQ
  have hR : r reserved (S.image π)=S.card := (hLift reserved hReserved S).symm.trans (hS reserved)
  obtain ⟨hInj,hCard,hObj⟩ := sparse_copy_reserved_projection π (r reserved) (hc reserved) S hR q
  refine ⟨S.image π,?_,by rwa [hObj]⟩
  intro c
  by_cases h : retained c
  · exact ((hLift c h S).symm.trans (hS c)).trans hCard.symm
  · obtain ⟨a,ha,hRep⟩ := sparse_copy_resolved_matching π (slot c) (adj c) S hInj
      (hResolved c h S (hS c)) (fun f _ => hAdj c h f)
    exact hMatch c h (S.image π) a ha hRep

#print axioms sparse_copy_objective_transfer
end
end MatroidBounds
