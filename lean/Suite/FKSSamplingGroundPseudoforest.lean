import Suite.FKSSamplingPathEnds
import Suite.FKSActiveIncidence

namespace FKS
open SimpleGraph
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Ground graph of the two-edges, not the graph on matching labels. -/
def groundTwoGraph (ed : E→Finset V) : SimpleGraph V where
  Adj u v := u≠v ∧ ∃ e, ed e={u,v}
  symm := by
    rintro u v ⟨hn,e,h⟩
    exact ⟨hn.symm,e,by simpa [Finset.pair_comm] using h⟩
  loopless := by intro u H; exact H.1 rfl

abbrev groundTwoComponent (ed : E→Finset V) (C : (groundTwoGraph ed).ConnectedComponent) :
    SimpleGraph C.supp := (groundTwoGraph ed).induce C.supp

/-- Each actual graph edge is the two-element support of an actual label. -/
theorem groundTwoComponent_edge_label (ed : E→Finset V)
    (C : (groundTwoGraph ed).ConnectedComponent) (a : (groundTwoComponent ed C).edgeSet) :
    ∃ e : E, ∀ u : V, u∈ed e ↔ ∃ v : C.supp, v∈a.val ∧ v.val=u := by
  obtain ⟨a,ha⟩ := a
  induction a using Sym2.ind with
  | h v w =>
    change (v.val ≠ w.val ∧ ∃ e, ed e = {v.val,w.val}) at ha
    obtain ⟨_,e,rflE⟩ := ha
    refine ⟨e,fun u=>?_⟩
    rw [rflE,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨v,by simp,rfl⟩
      · exact ⟨w,by simp,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      rcases (Sym2.mem_iff.mp hz) with H|H
      · exact Or.inl (congrArg Subtype.val H)
      · exact Or.inr (congrArg Subtype.val H)

theorem groundTwoComponent_same_edge_of_same_support (ed : E→Finset V)
    (C : (groundTwoGraph ed).ConnectedComponent) (a b : (groundTwoComponent ed C).edgeSet)
    (h : ∀ u : C.supp, u∈a.val ↔ u∈b.val) : a=b :=
  Subtype.ext (Sym2.ext h)

/-- Every induced connected component of the actual ground two-graph
has at most as many edges as vertices at a positive basic solution. -/
theorem groundTwoComponent_card_of_basic (ed : E→Finset V)
    (x : E→ℝ) (hx : x ∈ ({x | Feasible ed x} : Set (E → ℝ)).extremePoints ℝ)
    (hp : ∀ e,0<x e) (C : (groundTwoGraph ed).ConnectedComponent) :
    Nat.card (groundTwoComponent ed C).edgeSet ≤ Nat.card C.supp := by
  classical
  let G := groundTwoComponent ed C
  choose f hf using groundTwoComponent_edge_label ed C
  have hInject : Function.Injective f := by
    intro a b he
    apply groundTwoComponent_same_edge_of_same_support ed C
    intro u
    have hEq (w : G.edgeSet) :
        u∈w.val ↔ u.val∈ed (f w) := by
      rw [hf w]
      refine ⟨fun h=>⟨u,h,rfl⟩,?_⟩
      rintro ⟨v,hv,heq⟩
      have H : v=u := Subtype.ext heq
      simpa [H] using hv
    rw [hEq a,hEq b,he]
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  letI : Fintype C.supp := Fintype.ofFinite _
  let L := Finset.univ.image f
  have hCard : L.card = Fintype.card G.edgeSet := Finset.card_image_of_injective _ hInject
  have hVert : (L.biUnion ed : Set V) ⊆ C.supp := by
    intro u hu
    obtain ⟨e,he,hu'⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨v,_,rfl⟩ := (hf a u).mp hu'
    exact v.property
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← hCard]
  have hU : Fintype.card (↥(L.biUnion ed)) ≤ Fintype.card C.supp :=
    Fintype.card_le_of_injective (fun v : ↥(L.biUnion ed) => (⟨v.val,hVert v.property⟩ : C.supp))
      (fun u v H => Subtype.ext (congrArg (fun v : C.supp => v.val) H))
  rw [Fintype.card_coe] at hU
  exact (feasible_critical_forest ed x hx hp L).trans hU

#print axioms groundTwoComponent_card_of_basic
end
end FKS
