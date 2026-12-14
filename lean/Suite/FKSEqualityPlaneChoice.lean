import Suite.FKSExchange

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
variable {V E I : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [DecidableEq I] [Fintype I]

/-- If every selection of one label per plane is an optimizing matching,
a positive-price edge must hit all lines of one of the planes. This
implements the finite simultaneous selection in the nonbasic equality
argument, rather than assuming a common plane. -/
theorem positive_edge_hits_entire_plane (ed : E → Finset V) (price : E → ℝ)
    (parts : I → Finset E) (he : ∀ e, (ed e).Nonempty) (e : E) (hpos : 0 < price e)
    (hop : ∀ choose : I → E, (∀ i, choose i ∈ parts i) →
        MaximalWeight ed price (Finset.univ.image choose)) :
    ∃ i, ∀ f ∈ parts i, (ed e ∩ ed f).Nonempty := by
  classical
  by_contra! H
  let pp (i : I) := (H i).choose
  have hm (i : I) : pp i ∈ parts i := (H i).choose_spec.1
  have hdis (i : I) : Disjoint (ed e) (ed (pp i)) := by
    by_contra hd
    exact (H i).choose_spec.2 (Finset.not_disjoint_iff_nonempty_inter.mp hd)
  let M := Finset.univ.image pp
  have Hempty : blockers ed M e = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨g,hg⟩
    obtain ⟨hgM,hgD⟩ := Finset.mem_filter.mp hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hgM
    exact hgD (hdis i)
  have Hswap := optimum_exchange_bound ed price M {e} he (hop pp hm) (by simp [Matching])
  have Hcontra : price e ≤ 0 := by
    simpa [Finset.singleton_biUnion,Hempty] using Hswap
  exact hpos.not_le Hcontra

#print axioms positive_edge_hits_entire_plane
end
end FKS
