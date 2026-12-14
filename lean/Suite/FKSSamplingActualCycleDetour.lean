import Suite.FKSSamplingCycleSubgraph

namespace FKS
open SimpleGraph
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def samplingCycleCluster (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (D : (groundTwoGraph ed).ConnectedComponent) : SimpleGraph D.supp where
  Adj x y := x≠y ∧ ∃ v : ↥a ⊕ ↥b,linkComponentMk ed a b v=C ∧ ed (samplingTagLabel v)={x.val,y.val}
  symm := by
    rintro x y ⟨hne,v,hv,he⟩
    exact ⟨hne.symm,v,hv,he.trans (Finset.pair_comm _ _)⟩
  loopless := by intro x H; exact H.1 rfl

theorem sampling_cycle_cluster_le (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (D : (groundTwoGraph ed).ConnectedComponent) :
    samplingCycleCluster ed a b C D≤groundTwoComponent ed D := by
  intro u v H
  obtain ⟨hne,i,_,hi⟩ := H
  exact ⟨fun h=>hne (Subtype.ext h),samplingTagLabel i,hi⟩

theorem actual_sampled_cluster_lifted_reachable (ed : E→Finset V) (a b : Finset E)
    (C : MatchingLinkComponent ed a b) (D : (groundTwoGraph ed).ConnectedComponent)
    (hRank : ∀ v : ↥a ⊕ ↥b,linkComponentMk ed a b v=C→(ed (samplingTagLabel v)).card=2)
    (v w : ↥a ⊕ ↥b) (hv : linkComponentMk ed a b v=C) (hw : linkComponentMk ed a b w=C)
    (r t : D.supp) (hr : r.val∈ed (samplingTagLabel v)) (ht : t.val∈ed (samplingTagLabel w)) :
    (samplingCycleCluster ed a b C D).Reachable r t := by
  classical
  let J := samplingCycleCluster ed a b C D
  have hIn (i : ↥a ⊕ ↥b) (hi : linkComponentMk ed a b i=C) (z : V) (hz : z∈ed (samplingTagLabel i)) :
      z∈D.supp := by
    apply (D.mem_supp_iff z).mpr
    have H := sampled_component_ground_connected ed (groundTwoGraph ed) a b C
      (fun q hq j hj k hk H=>sampled_rank_two_ground_edge ed (samplingTagLabel q) (hRank q hq) j k hj hk H)
      v i hv hi r.val z hr hz
    exact (ConnectedComponent.sound H).symm.trans ((D.mem_supp_iff r.val).mp r.property)
  have hEdge (q : ↥a ⊕ ↥b) (hq : linkComponentMk ed a b q=C) (x y : D.supp)
      (hx : x.val∈ed (samplingTagLabel q)) (hy : y.val∈ed (samplingTagLabel q)) (hne : x≠y) :
      J.Adj x y := by
    refine ⟨hne,q,hq,?_⟩
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hx
      · simpa only [Finset.mem_singleton.mp hj] using hy
    · simp [hRank q hq,Finset.card_pair,show x.val≠y.val from fun h=>hne (Subtype.ext h)]
  let P (q : ↥a ⊕ ↥b) : Prop :=
    linkComponentMk ed a b q=C → ∀ y : D.supp,y.val∈ed (samplingTagLabel q)→J.Reachable r y
  have step (i j : ↥a ⊕ ↥b) (hh : matchingLinkAdj ed a b i j) : P i→P j := by
    intro hI hJ y hY
    have hi : linkComponentMk ed a b i=C := (Quot.sound hh).trans hJ
    obtain ⟨z,hz⟩ := sampled_adjacent_labels_touch ed a b i j hh
    let z' : D.supp := ⟨z,hIn i hi z (Finset.mem_inter.mp hz).1⟩
    have H := hI hi z' (Finset.mem_inter.mp hz).1
    by_cases HD : z'=y
    · exact HD ▸ H
    · exact H.trans (hEdge j hJ z' y (Finset.mem_inter.mp hz).2 hY HD).reachable
  let Q : MatchingLinkComponent ed a b→Prop :=
    Quot.lift P (fun i j H=>propext ⟨step i j H,step j i (matchingLinkAdj_symmetric ed a b H)⟩)
  have hQR : P v=P w := congrArg Q (hv.trans hw.symm)
  have hPV : P v := by
    intro hV y hY
    by_cases HD : r=y
    · exact HD ▸ SimpleGraph.Reachable.refl (G:=J) r
    · exact (hEdge v hV r y hr hY HD).reachable
  exact (hQR ▸ hPV) hw t ht

theorem actual_sampled_cycle_keeps_every_old_arc_edge (ed : E→Finset V) (x : E→ℝ)
    (hx : x∈({x | Feasible ed x} : Set (E→ℝ)).extremePoints ℝ) (hp : ∀ e,0<x e)
    (hInj : Function.Injective ed)
    (a b : Finset E) (C : MatchingLinkComponent ed a b) (D : (groundTwoGraph ed).ConnectedComponent)
    {r t z z' : D.supp} (h : (groundTwoComponent ed D).Adj r t)
    (p : (groundTwoComponent ed D).Walk r z) (hTrail : p.IsTrail)
    (hFirst : s(r,t)∈p.edges) (hLast : s(z',z)∈p.edges)
    (hEnd : ¬(groundTwoComponent ed D).IsBridge s(z',z))
    (first : E) (hfirst : ed first={r.val,t.val})
    (hRank : ∀ v : ↥a ⊕ ↥b,linkComponentMk ed a b v=C→(ed (samplingTagLabel v)).card=2)
    (hEx : ∀ v : ↥a ⊕ ↥b,linkComponentMk ed a b v=C→samplingTagLabel v≠first)
    (v w : ↥a ⊕ ↥b) (hv : linkComponentMk ed a b v=C) (hw : linkComponentMk ed a b w=C)
    (hr : r.val∈ed (samplingTagLabel v)) (ht : t.val∈ed (samplingTagLabel w))
    (u y : D.supp) (hRest : s(u,y)∈p.edges) (hDifferent : s(u,y)≠s(r,t))
    (line : E) (hline : ed line={u.val,y.val}) :
    ∃ j : ↥a ⊕ ↥b,linkComponentMk ed a b j=C ∧ samplingTagLabel j=line := by
  let J := samplingCycleCluster ed a b C D
  have hNo : s(r,t)∉J.edgeSet := by
    intro H
    obtain ⟨_,j,hC,Hj⟩ := (SimpleGraph.mem_edgeSet _).mp H
    exact hEx j hC (hInj (Hj.trans hfirst.symm))
  have hReach := (actual_sampled_cluster_lifted_reachable ed a b C D hRank v w hv hw r t hr ht).symm
  have H :=
    actual_ground_detour_subgraph_contains_old_rest ed x hx hp D h p hTrail hFirst hLast hEnd J
      (sampling_cycle_cluster_le ed a b C D) hNo hReach _ hRest hDifferent
  obtain ⟨_,j,hC,Hj⟩ := (SimpleGraph.mem_edgeSet _).mp H
  exact ⟨j,hC,hInj (Hj.trans hline.symm)⟩

#print axioms actual_sampled_cluster_lifted_reachable
#print axioms actual_sampled_cycle_keeps_every_old_arc_edge
end
end FKS
