import Suite.FKSGroupGraphSum
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def actualSimpleGraph (edges : E → Finset V) (s t : Finset E) :
    SimpleGraph ((↥s) ⊕ (↥t)) :=
  ⟨matchingLinkAdj edges s t,matchingLinkAdj_symmetric edges s t,matchingLinkAdj_irrefl edges s t⟩

theorem matchingLink_reachable_iff (edges : E → Finset V) (s t : Finset E)
    (v w : (↥s) ⊕ (↥t)) :
    (actualSimpleGraph edges s t).Reachable v w ↔ Relation.EqvGen (matchingLinkAdj edges s t) v w := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Relation.EqvGen.refl _
    | cons ha p ih => exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ha) ih
  · intro H
    induction H with
    | rel _ _ h => exact ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil⟩
    | refl _ => exact SimpleGraph.Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem actual_vertices_eq_supp (edges : E → Finset V) (s t : Finset E)
    (v : (↥s) ⊕ (↥t)) :
    (actualComponentVertices edges s t (linkComponentMk edges s t v) : Set ((↥s) ⊕ (↥t))) =
      ((actualSimpleGraph edges s t).connectedComponentMk v).supp := by
  classical
  ext w
  simp only [Finset.mem_coe, actualComponentVertices, Finset.mem_filter,Finset.mem_univ,true_and,
    SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  exact (linkComponentMk_eq_iff edges s t w v).trans (matchingLink_reachable_iff edges s t w v).symm

abbrev actualInducedGraph (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) : SimpleGraph (↥(actualComponentVertices edges s t C)) :=
  (actualSimpleGraph edges s t).induce (actualComponentVertices edges s t C : Set ((↥s) ⊕ (↥t)))

theorem actualInducedGraph_connected (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) :
    (actualInducedGraph edges s t C).Connected := by
  classical
  obtain ⟨v,rfl⟩ := C.exists_rep
  unfold actualInducedGraph
  have HH := congrArg (fun U : Set ((↥s) ⊕ (↥t)) =>
    ((actualSimpleGraph edges s t).induce U).Connected) (actual_vertices_eq_supp edges s t v)
  exact HH.mpr (SimpleGraph.ConnectedComponent.connected_induce_supp _)

/-- Send the labelled ordered pair to the undirected edge in the induced
finite subgraph; bipartiteness makes the ordering canonical. -/
def actualComponentEdgeMap (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) :
    (↥(actualComponentLinks edges s t C)) → ↥((actualInducedGraph edges s t C).edgeSet) := by
  classical
  intro p
  exact
    let H := actualComponentLinks_endpoints edges s t C p.1 p.2
    let a : ↥(actualComponentVertices edges s t C) := ⟨Sum.inl p.1.1,H.1⟩
    let b : ↥(actualComponentVertices edges s t C) := ⟨Sum.inr p.1.2,H.2⟩
    ⟨Sym2.mk (a,b), by
      change matchingLinkAdj edges s t (.inl p.1.1) (.inr p.1.2)
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2⟩

theorem actualComponentEdgeMap_bijective (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) :
    Function.Bijective (actualComponentEdgeMap edges s t C) := by
  classical
  constructor
  · intro p q H
    have HH := (Sym2.eq_iff.mp (congrArg Subtype.val H))
    rcases HH with ⟨L,R⟩|⟨L,R⟩
    · have L' : Sum.inl p.1.1 = (Sum.inl q.1.1 : (↥s) ⊕ (↥t)) := congrArg Subtype.val L
      have R' : Sum.inr p.1.2 = (Sum.inr q.1.2 : (↥s) ⊕ (↥t)) := congrArg Subtype.val R
      exact Subtype.ext (Prod.ext (Sum.inl.inj L') (Sum.inr.inj R'))
    · have L' : Sum.inl p.1.1 = (Sum.inr q.1.2 : (↥s) ⊕ (↥t)) := congrArg Subtype.val L
      cases L'
  · rintro ⟨edge,he⟩
    induction edge using Sym2.ind with
    | h a b =>
      obtain ⟨a,ha⟩ := a
      obtain ⟨b,hb⟩ := b
      change matchingLinkAdj edges s t a b at he
      cases a with
      | inl a =>
        cases b with
        | inl b => exact he.elim
        | inr b =>
          have hp : (a,b) ∈ actualComponentLinks edges s t C :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,(Finset.mem_filter.mp ha).2⟩
          exact ⟨⟨(a,b),hp⟩,Subtype.ext rfl⟩
      | inr a =>
        cases b with
        | inl b =>
          have hp : (b,a) ∈ actualComponentLinks edges s t C :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,(Finset.mem_filter.mp hb).2⟩
          refine ⟨⟨(b,a),hp⟩,Subtype.ext ?_⟩
          apply Sym2.eq_iff.mpr
          exact Or.inr ⟨rfl,rfl⟩
        | inr b => exact he.elim

theorem actual_component_graph_card_cases (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) :
    let G := actualInducedGraph edges s t C
    let n := (actualComponentVertices edges s t C).card
    let d := (actualComponentLinks edges s t C).card
    (G.IsTree ∧ n=d+1) ∨ (¬G.IsTree ∧ n≤d) := by
  classical
  intro G n d
  have he : Nat.card G.edgeSet = d := by
    rw [← Nat.card_congr (Equiv.ofBijective _ (actualComponentEdgeMap_bijective edges s t C))]
    simp [d,Nat.card_eq_fintype_card]
  have hv : Nat.card (↥(actualComponentVertices edges s t C)) = n := by
    simp [n,Nat.card_eq_fintype_card]
  have hc : G.Connected := actualInducedGraph_connected edges s t C
  have H := hc.card_vert_le_card_edgeSet_add_one
  rw [hv,he] at H
  by_cases ht : G.IsTree
  · have ht' := ((SimpleGraph.isTree_iff_connected_and_card).mp ht).2
    rw [he,hv] at ht'
    exact Or.inl ⟨ht,ht'.symm⟩
  · right
    refine ⟨ht,?_⟩
    by_contra! hn
    have hEq : d+1=n := by omega
    exact ht ((SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hc,by rwa [he,hv]⟩)

#print axioms matchingLink_reachable_iff
#print axioms actualComponentEdgeMap_bijective
#print axioms actual_component_graph_card_cases
end
end FKS
