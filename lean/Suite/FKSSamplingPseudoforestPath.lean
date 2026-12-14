import Suite.FKSSamplingUnicyclic

namespace FKS
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A trail crossing a bridge has no edge-avoiding substitute between its endpoints. -/
theorem bridge_mem_of_trail_mem {u v : V} (p : G.Walk u v) (hp : p.IsTrail)
    {e : Sym2 V} (he : e ∈ p.edges) (hb : G.IsBridge e) (q : G.Walk u v) :
    e ∈ q.edges := by
  classical
  induction p with
  | nil => simp at he
  | @cons u w v h p ih =>
    obtain ⟨hP, hN⟩ := (Walk.cons_isTrail_iff h p).mp hp
    by_cases hE : e=s(u,w)
    · subst e
      by_contra hq
      have hDetour := (SimpleGraph.isBridge_iff_adj_and_forall_walk_mem_edges.mp hb).2
        (q.append p.reverse)
      rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at hDetour
      exact hDetour.elim hq hN
    · have hpe : e∈p.edges := by simpa [Walk.edges_cons, hE] using he
      have hNe : e≠s(w,u) := by simpa [Sym2.eq_swap] using hE
      have H := ih hP hpe (Walk.cons h.symm q)
      simpa [Walk.edges_cons, hNe] using H

/-- A walk between two vertices on a cycle avoiding every edge absent from that cycle. -/
theorem cycle_vertices_walk {z u v : V} (c : G.Walk z z)
    (hu : u∈c.support) (hv : v∈c.support) :
    ∃ p : G.Walk u v, ∀ a∈p.edges, a∈c.edges := by
  classical
  let p := c.dropUntil u hu
  let q := c.takeUntil v hv
  refine ⟨p.append q, ?_⟩
  intro a ha
  rw [Walk.edges_append,List.mem_append] at ha
  rcases ha with H|H
  · rw [← c.take_spec hu, Walk.edges_append, List.mem_append]
    exact Or.inr H
  · rw [← c.take_spec hv, Walk.edges_append, List.mem_append]
    exact Or.inl H

/-- An edge of any trail between vertices of the same cycle cannot be a bridge. -/
theorem no_bridge_between_cycle_vertices {z u v : V} (c : G.Walk z z) (hc : c.IsCycle)
    (hu : u∈c.support) (hv : v∈c.support) (p : G.Walk u v) (hp : p.IsTrail)
    {e : Sym2 V} (he : e∈p.edges) : ¬G.IsBridge e := by
  intro hb
  obtain ⟨q,hq⟩ := cycle_vertices_walk c hu hv
  exact (SimpleGraph.isBridge_iff_mem_and_forall_cycle_not_mem.mp hb).2 c hc
    (hq e (bridge_mem_of_trail_mem p hp he hb q))

variable [Finite V]

/-- If a trail starts and ends on the same cycle in a connected
pseudoforest component, then it lies on the cycle. -/
theorem pseudoforest_trail_between_cycle_vertices
    (hC : G.Connected) (hsize : Nat.card G.edgeSet ≤ Nat.card V)
    {z u v : V} (c : G.Walk z z) (hc : c.IsCycle)
    (hu : u∈c.support) (hv : v∈c.support) (p : G.Walk u v) (hp : p.IsTrail) :
    ∀ e∈p.edges, e∈c.edges := by
  intro e he
  exact every_nonbridge_mem_cycle hC hsize (p.edges_subset_edgeSet he)
    (no_bridge_between_cycle_vertices c hc hu hv p hp he) c hc

#print axioms pseudoforest_trail_between_cycle_vertices
end FKS
