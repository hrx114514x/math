import Suite.FKSSamplingB6EndpointContext

namespace FKS
open SimpleGraph
set_option maxHeartbeats 1650000
set_option linter.unusedSectionVars false
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

theorem sampling_adj_inside_connected_component (D : G.ConnectedComponent)
    {u v : V} (h : G.Adj u v) (hu : u∈D.supp) : v∈D.supp :=
  (D.mem_supp_iff v).mpr ((ConnectedComponent.sound h.reachable).symm.trans ((D.mem_supp_iff u).mp hu))

def samplingWalkLiftToComponent (D : G.ConnectedComponent) {u v : V} (p : G.Walk u v)
    (hu : u∈D.supp) (hv : v∈D.supp) : (G.induce D.supp).Walk ⟨u,hu⟩ ⟨v,hv⟩ :=
  Walk.rec (motive:=fun a b _ => (ha : a∈D.supp) → (hb : b∈D.supp) →
    (G.induce D.supp).Walk ⟨a,ha⟩ ⟨b,hb⟩)
    (fun _ _=>Walk.nil)
    (fun h _ ih ha hb=>Walk.cons h (ih (sampling_adj_inside_connected_component D h ha) hb))
    p hu hv

theorem sampling_walk_lift_to_component_edges (D : G.ConnectedComponent) {u v : V}
    (p : G.Walk u v) (hu : u∈D.supp) (hv : v∈D.supp) :
    (samplingWalkLiftToComponent D p hu hv).edges.map
      (Sym2.map (fun w : D.supp=>w.val))=p.edges := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [samplingWalkLiftToComponent,Walk.edges_cons,List.map_cons]
    change _ :: (samplingWalkLiftToComponent D p (sampling_adj_inside_connected_component D h hu) hv).edges.map
      (Sym2.map (fun w : D.supp=>w.val))=_ 
    rw [ih]
    rfl

/-- Being a bridge in the true connected component is equivalent to
being a bridge of the ambient ground graph. In particular the
orientation may be selected in the induced finite component. -/
theorem sampling_component_bridge_ambient (D : G.ConnectedComponent) (r t : D.supp)
    (H : (G.induce D.supp).IsBridge s(r,t)) : G.IsBridge s(r.val,t.val) := by
  obtain ⟨Hadj,Hwalk⟩ := SimpleGraph.isBridge_iff_adj_and_forall_walk_mem_edges.mp H
  apply SimpleGraph.isBridge_iff_adj_and_forall_walk_mem_edges.mpr
  refine ⟨Hadj,fun p=>?_⟩
  let q := samplingWalkLiftToComponent D p r.property t.property
  have Hq := Hwalk q
  have Hmap : s(r.val,t.val)∈q.edges.map (Sym2.map (fun w : D.supp=>w.val)) :=
    List.mem_map.mpr ⟨s(r,t),Hq,rfl⟩
  dsimp [q] at Hmap
  rw [sampling_walk_lift_to_component_edges] at Hmap
  exact Hmap

#print axioms sampling_component_bridge_ambient
end
end FKS
