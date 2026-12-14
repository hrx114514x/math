import Suite.FKSSamplingGroundOpening
import Suite.FKSSamplingCleanComponents

namespace FKS
open SimpleGraph
noncomputable section
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingTagLabel {a b : Finset E} (v : ↥a ⊕ ↥b) : E :=
  v.elim Subtype.val Subtype.val

theorem sampled_adjacent_labels_touch (ed : E→Finset V) (a b : Finset E)
    (v w : ↥a ⊕ ↥b) (H : matchingLinkAdj ed a b v w) :
    (ed (samplingTagLabel v)∩ed (samplingTagLabel w)).Nonempty := by
  cases v <;> cases w <;> simp only [matchingLinkAdj] at H
  · exact H
  · simpa [samplingTagLabel,Finset.inter_comm] using H

/-- A connected component on sampled labels maps to a genuinely
connected set of physical ground points whenever each of its edges
lies in the ground graph under consideration. -/
theorem sampled_component_ground_connected (ed : E→Finset V) (G : SimpleGraph V)
    (a b : Finset E) (C : MatchingLinkComponent ed a b)
    (H : ∀ v : ↥a ⊕ ↥b,linkComponentMk ed a b v=C→
      ∀ j∈ed (samplingTagLabel v),∀ k∈ed (samplingTagLabel v),j≠k→G.Adj j k)
    (v w : ↥a ⊕ ↥b) (hv : linkComponentMk ed a b v=C) (hw : linkComponentMk ed a b w=C)
    (r t : V) (hr : r∈ed (samplingTagLabel v)) (ht : t∈ed (samplingTagLabel w)) :
    G.Reachable r t := by
  let P (v : ↥a ⊕ ↥b) : Prop :=
    linkComponentMk ed a b v=C → ∀ z∈ed (samplingTagLabel v),G.Reachable r z
  have step (v w : ↥a ⊕ ↥b) (Hedge : matchingLinkAdj ed a b v w) : P v→P w := by
    intro Hv HW z hz
    have HV : linkComponentMk ed a b v=C := (Quot.sound Hedge).trans HW
    obtain ⟨q,hq⟩ := sampled_adjacent_labels_touch ed a b v w Hedge
    have Hreach := Hv HV q (Finset.mem_inter.mp hq).1
    by_cases He : q=z
    · exact He ▸ Hreach
    · exact Hreach.trans (H w HW q (Finset.mem_inter.mp hq).2 z hz He).reachable
  let liftP : MatchingLinkComponent ed a b → Prop :=
    Quot.lift P (fun v w h=>propext ⟨step v w h,step w v (matchingLinkAdj_symmetric ed a b h)⟩)
  have hE : P v=P w := congrArg liftP (hv.trans hw.symm)
  have hPv : P v := by
    intro HV z hz
    by_cases He : r=z
    · exact He ▸ SimpleGraph.Reachable.refl (G:=G) r
    · exact (H v HV r hr z hz He).reachable
  exact (hE ▸ hPv) hw t ht

theorem sampled_rank_two_ground_edge (ed : E→Finset V) (e : E)
    (hr : (ed e).card=2) (x y : V) (hx : x∈ed e) (hy : y∈ed e) (hn : x≠y) :
    (groundTwoGraph ed).Adj x y := by
  refine ⟨hn,e,?_⟩
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hx
    · simpa only [Finset.mem_singleton.mp hz] using hy
  · simp [hr,Finset.card_pair,hn]

theorem unordered_pair_same_finset {x y r t : V} (h : s(x,y)=s(r,t)) :
    ({x,y}:Finset V)={r,t} := by
  ext u
  have hu := congrArg (fun e : Sym2 V=>u∈e) h
  change (u∈s(x,y))=(u∈s(r,t)) at hu
  simpa only [Finset.mem_insert,Finset.mem_singleton,Sym2.mem_iff] using (Iff.of_eq hu)

theorem physical_walk_avoid_bridge {G : SimpleGraph V} {r t : V}
    (q : (G.deleteEdges {s(r,t)}).Walk r t) : ¬G.IsBridge s(r,t) := by
  have hEq : ∀ {u v} (p : (G.deleteEdges {s(r,t)}).Walk u v),
    (p.mapLe (SimpleGraph.deleteEdges_le {s(r,t)})).edges=p.edges := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h p ih => simp only [SimpleGraph.Walk.mapLe,Walk.map_cons,Walk.edges_cons,ih] <;> rfl
  intro hB
  have H := (SimpleGraph.isBridge_iff_adj_and_forall_walk_mem_edges.mp hB).2
    (q.mapLe (SimpleGraph.deleteEdges_le {s(r,t)}))
  rw [hEq] at H
  exact ((SimpleGraph.deleteEdges_adj.mp
    ((SimpleGraph.mem_edgeSet _).mp (q.edges_subset_edgeSet H))).2) (Set.mem_singleton _)

theorem actual_two_component_detour_not_bridge (ed : E→Finset V)
    (hInj : Function.Injective ed) (a b : Finset E) (C : MatchingLinkComponent ed a b)
    (old : E) (r t : V) (ho : ed old={r,t})
    (hRank : ∀ v : ↥a ⊕ ↥b,linkComponentMk ed a b v=C→(ed (samplingTagLabel v)).card=2)
    (hEx : ∀ v : ↥a ⊕ ↥b,linkComponentMk ed a b v=C→samplingTagLabel v≠old)
    (v w : ↥a ⊕ ↥b) (hv : linkComponentMk ed a b v=C) (hw : linkComponentMk ed a b w=C)
    (hr : r∈ed (samplingTagLabel v)) (ht : t∈ed (samplingTagLabel w)) :
    ¬(groundTwoGraph ed).IsBridge s(r,t) := by
  let G := (groundTwoGraph ed).deleteEdges {s(r,t)}
  have hWithin (v : ↥a ⊕ ↥b) (hv : linkComponentMk ed a b v=C) (x : V) (hx : x∈ed (samplingTagLabel v))
    (y : V) (hy : y∈ed (samplingTagLabel v)) (hxy : x≠y) : G.Adj x y := by
    have H := sampled_rank_two_ground_edge ed (samplingTagLabel v) (hRank v hv) x y hx hy hxy
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨H,?_⟩
    intro Hdel
    have Hpair := unordered_pair_same_finset (Set.mem_singleton_iff.mp Hdel)
    have Hsupp : ({x,y}:Finset V)=ed (samplingTagLabel v) := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact hx
        · simpa only [Finset.mem_singleton.mp hz] using hy
      · simp [hRank v hv,Finset.card_pair,hxy]
    exact hEx v hv (hInj (Hsupp.symm.trans (Hpair.trans ho.symm)))
  obtain ⟨q⟩ := sampled_component_ground_connected ed G a b C hWithin v w hv hw r t hr ht
  exact physical_walk_avoid_bridge q

#print axioms sampled_component_ground_connected
#print axioms actual_two_component_detour_not_bridge
end
end FKS
