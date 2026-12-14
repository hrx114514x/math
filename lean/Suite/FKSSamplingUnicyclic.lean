import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

namespace FKS
open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- On a connected graph with at most as many edges as vertices, removing
any edge of a cycle leaves a tree. -/
theorem delete_nonbridge_isTree (hc : G.Connected) (hsize : Nat.card G.edgeSet ≤ Nat.card V)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hn : ¬G.IsBridge e) :
    (G.deleteEdges {e}).IsTree := by
  classical
  obtain ⟨x,y⟩ := e
  letI : Fintype V := Fintype.ofFinite V
  have hcon := hc.connected_delete_edge_of_not_isBridge hn
  have heF : s(x,y) ∈ G.edgeFinset := by simpa using he
  have hcard : Nat.card (G.deleteEdges {s(x,y)}).edgeSet + 1 = Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card, ← SimpleGraph.edgeFinset_card]
    have hE : (G.deleteEdges {s(x,y)}).edgeFinset = G.edgeFinset.erase s(x,y) := by
      ext p
      simp [SimpleGraph.edgeSet_deleteEdges, and_comm]
    rw [hE, Finset.card_erase_add_one heF]
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hcon, ?_⟩
  have hlow : Nat.card V ≤ Nat.card (G.deleteEdges {s(x,y)}).edgeSet + 1 :=
    hcon.card_vert_le_card_edgeSet_add_one
  change Nat.card (G.deleteEdges {s(x,y)}).edgeSet + 1 = Nat.card V
  exact le_antisymm (hcard.le.trans hsize) hlow

theorem every_nonbridge_mem_cycle (hc : G.Connected)
    (hsize : Nat.card G.edgeSet ≤ Nat.card V) {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hn : ¬G.IsBridge e) {v : V}
    (p : G.Walk v v) (hp : p.IsCycle) : e ∈ p.edges := by
  classical
  by_contra h
  have hD : ∀ a, a ∈ p.edges → ¬a ∈ ({e} : Set (Sym2 V)) := by
    intro a ha hS
    obtain rfl : a = e := Set.mem_singleton_iff.mp hS
    exact h ha
  exact (delete_nonbridge_isTree hc hsize he hn).IsAcyclic _ (SimpleGraph.Walk.IsCycle.toDeleteEdges G ({e} : Set (Sym2 V)) hp hD)

/-- All cycles of a connected pseudoforest component have the same edges. -/
theorem connected_pseudoforest_cycle_edges (hc : G.Connected)
    (hsize : Nat.card G.edgeSet ≤ Nat.card V) {u v : V}
    (p : G.Walk u u) (q : G.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle) :
    ∀ e, e ∈ p.edges ↔ e ∈ q.edges := by
  intro e
  constructor
  · intro he
    exact every_nonbridge_mem_cycle hc hsize (p.edges_subset_edgeSet he)
      (fun hb => (SimpleGraph.isBridge_iff_mem_and_forall_cycle_not_mem.mp hb).2 p hp he) q hq
  · intro he
    exact every_nonbridge_mem_cycle hc hsize (q.edges_subset_edgeSet he)
      (fun hb => (SimpleGraph.isBridge_iff_mem_and_forall_cycle_not_mem.mp hb).2 q hq he) p hp

#print axioms connected_pseudoforest_cycle_edges
end FKS
