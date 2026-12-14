import Suite.FKSSamplingBridgeDetour

namespace FKS
open SimpleGraph
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sampling_walk_mapLe_edges {W : Type*} {G J : SimpleGraph W} (H : J≤G)
    {a b : W} (q : J.Walk a b) : (q.mapLe H).edges=q.edges := by
  rw [Walk.mapLe,Walk.edges_map,Hom.coe_ofLE,Sym2.map_id,List.map_id]

theorem sampling_walk_mapLe_path {W : Type*} {G J : SimpleGraph W} (H : J≤G)
    {a b : W} (q : J.Walk a b) (hPath : q.IsPath) : (q.mapLe H).IsPath := by
  rw [Walk.isPath_def,Walk.mapLe,Walk.support_map,Hom.coe_ofLE,List.map_id]
  exact (Walk.isPath_def q).mp hPath

/-- Every old cyclic path edge other than the replaced first edge is
actually present in the replacement subgraph, not merely in the
ambient ground graph. -/
theorem actual_ground_detour_subgraph_contains_old_rest (ed : E→Finset V) (x : E→ℝ)
    (hx : x ∈ ({x | Feasible ed x} : Set (E → ℝ)).extremePoints ℝ) (hp : ∀ e,0<x e)
    (C : (groundTwoGraph ed).ConnectedComponent)
    {r t v w : C.supp} (h : (groundTwoComponent ed C).Adj r t)
    (p : (groundTwoComponent ed C).Walk r v) (hTrail : p.IsTrail)
    (hFirst : s(r,t)∈p.edges) (hLast : s(w,v)∈p.edges)
    (hEnd : ¬(groundTwoComponent ed C).IsBridge s(w,v))
    (J : SimpleGraph C.supp) (hJ : J≤groundTwoComponent ed C)
    (hAvoid : s(r,t)∉J.edgeSet) (hReach : J.Reachable t r) :
    ∀ e∈p.edges,e≠s(r,t)→e∈J.edgeSet := by
  classical
  obtain ⟨Q⟩ := hReach
  let q := Q.toPath
  let w : (groundTwoComponent ed C).Walk t r := (q : J.Walk t r).mapLe hJ
  have wP : w.IsPath := sampling_walk_mapLe_path hJ (q : J.Walk t r) q.property
  have wE : w.edges=(q : J.Walk t r).edges := sampling_walk_mapLe_edges hJ (q : J.Walk t r)
  have hNo : s(r,t)∉w.edges := by
    rw [wE]
    exact fun H=>hAvoid (Walk.edges_subset_edgeSet _ H)
  have H := ground_opening_detour ed x hx hp C h p hTrail hFirst hLast hEnd ⟨w,wP⟩ hNo
  intro e he hne
  have hQ : e∈w.edges := H e he hne
  rw [wE] at hQ
  exact Walk.edges_subset_edgeSet _ hQ

#print axioms actual_ground_detour_subgraph_contains_old_rest
end
end FKS
