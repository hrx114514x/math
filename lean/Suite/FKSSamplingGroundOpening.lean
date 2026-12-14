import Suite.FKSSamplingGroundPseudoforest

namespace FKS
open SimpleGraph
noncomputable section

/-- The all-two detour in a basic component must use the rest of the
old on-cycle path. This also rules out every detour in the bridge case. -/
theorem ground_opening_detour {V E : Type} [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E] (ed : E→Finset V) (x : E→ℝ)
    (hx : x ∈ ({x | Feasible ed x} : Set (E → ℝ)).extremePoints ℝ)
    (hp : ∀ e,0<x e) (C : (groundTwoGraph ed).ConnectedComponent)
    {u u' v v' : C.supp} (h : (groundTwoComponent ed C).Adj u u')
    (p : (groundTwoComponent ed C).Walk u v) (ht : p.IsTrail)
    (hfirst : s(u,u')∈p.edges) (hlast : s(v',v)∈p.edges)
    (hend : ¬(groundTwoComponent ed C).IsBridge s(v',v))
    (q : (groundTwoComponent ed C).Path u' u)
    (hq : s(u,u')∉(q : (groundTwoComponent ed C).Walk u' u).edges) :
    ∀ a∈p.edges, a≠s(u,u') → a∈(q : (groundTwoComponent ed C).Walk u' u).edges := by
  classical
  let G := groundTwoComponent ed C
  let d : G.Walk u u := Walk.cons h q
  have hd : d.IsCycle := q.cons_isCycle h hq
  have hdE : s(u,u')∈d.edges := List.mem_cons_self
  have hStart : ¬G.IsBridge s(u,u') := fun HB =>
    (SimpleGraph.isBridge_iff_mem_and_forall_cycle_not_mem.mp HB).2 d hd hdE
  have hConn := SimpleGraph.ConnectedComponent.connected_induce_supp C
  have hCard := groundTwoComponent_card_of_basic ed x hx hp C
  obtain ⟨z,c,hc,hIncl⟩ := pseudoforest_nonbridge_ends_same_cycle hConn hCard p ht
    hfirst hlast hStart hend
  intro a ha hne
  have Hd := (connected_pseudoforest_cycle_edges hConn hCard c d hc hd a).mp (hIncl a ha)
  simpa [d,Walk.edges_cons,hne] using Hd

#print axioms ground_opening_detour
end
end FKS
