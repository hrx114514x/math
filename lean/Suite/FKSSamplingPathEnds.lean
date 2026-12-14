import Suite.FKSSamplingPseudoforestPath

namespace FKS
open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- With non-bridge edges at each end, the entire original trail runs
along the same cycle in a connected pseudoforest component. -/
theorem pseudoforest_nonbridge_ends_same_cycle (hC : G.Connected)
    (hsize : Nat.card G.edgeSet ≤ Nat.card V) {u u' v v' : V}
    (p : G.Walk u v) (hp : p.IsTrail)
    (hfirst : s(u,u')∈p.edges) (hlast : s(v',v)∈p.edges)
    (hf : ¬G.IsBridge s(u,u')) (hl : ¬G.IsBridge s(v',v)) :
    ∃ z, ∃ c : G.Walk z z, c.IsCycle ∧ ∀ e∈p.edges, e∈c.edges := by
  classical
  have hA := p.adj_of_mem_edges hfirst
  rw [SimpleGraph.isBridge_iff_adj_and_forall_cycle_not_mem, and_iff_right hA] at hf
  push_neg at hf
  obtain ⟨z,c,hc,he⟩ := hf
  have hV := every_nonbridge_mem_cycle hC hsize (p.edges_subset_edgeSet hlast) hl c hc
  exact ⟨z,c,hc,pseudoforest_trail_between_cycle_vertices hC hsize c hc
    (c.fst_mem_support_of_mem_edges he) (c.snd_mem_support_of_mem_edges hV) p hp⟩

theorem pseudoforest_bridge_end_or_cycle (hC : G.Connected)
    (hsize : Nat.card G.edgeSet ≤ Nat.card V) {u u' v v' : V}
    (p : G.Walk u v) (hp : p.IsTrail)
    (hfirst : s(u,u')∈p.edges) (hlast : s(v',v)∈p.edges) :
    G.IsBridge s(u,u') ∨ G.IsBridge s(v',v) ∨
      ∃ z, ∃ c : G.Walk z z, c.IsCycle ∧ ∀ e∈p.edges, e∈c.edges := by
  classical
  by_cases hf : G.IsBridge s(u,u')
  · exact Or.inl hf
  by_cases hl : G.IsBridge s(v',v)
  · exact Or.inr (Or.inl hl)
  exact Or.inr (Or.inr (pseudoforest_nonbridge_ends_same_cycle hC hsize p hp hfirst hlast hf hl))

#print axioms pseudoforest_bridge_end_or_cycle
end FKS
