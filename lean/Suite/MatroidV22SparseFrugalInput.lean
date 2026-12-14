import Suite.MatroidV22SparseCircuitHypergraph

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I G : Type} [Fintype E] [Fintype I] [DecidableEq E] [DecidableEq G]

/-- Each added hyperedge in the frugal sequence contributes at least
two previously uncovered vertices. -/
def sparseFrugalFrom (covered : Finset E) : List (Finset E) → Prop
  | [] => True
  | A :: rest => 2≤(A\covered).card ∧ sparseFrugalFrom (covered∪A) rest

theorem sparse_frugal_union_cardinal (T : Finset E) (es : List (Finset E))
    (h : sparseFrugalFrom T es) :
    T.card+2*es.length≤(es.foldl (·∪·) T).card := by
  induction es generalizing T with
  | nil => simp
  | cons A es ih =>
    obtain ⟨hNew,hRest⟩ := h
    have hSub : (A\T).card+T.card=(T∪A).card := by
      have hd : Disjoint (A\T) T := by
        rw [Finset.disjoint_left]
        exact fun e he hf => (Finset.mem_sdiff.mp he).2 hf
      have he : (A\T)∪T=T∪A := by
        ext e
        simp only [Finset.mem_union,Finset.mem_sdiff]
        tauto
      rw [← Finset.card_union_of_disjoint hd,he]
    have hh := ih (T∪A) hRest
    simp only [List.foldl_cons,List.length_cons]
    omega

/-- Concrete witness type for the missing hypergraph domination
theorem; the combinatorial rank and cardinal interfaces are checked. -/
def sparseFrugalDomination (neighbors : E → Finset E) (dom : I → Finset E)
    (r : I → Finset E → ℕ) (A T : Finset E) (n : ℕ) : Prop :=
  ∃ es : List (Finset E),
    es.length=n ∧ T=es.foldl (·∪·) ∅ ∧ sparseFrugalFrom ∅ es ∧
      (∀ S∈es,S⊆A ∧ sparseRepresentativeHyperedge neighbors dom r S) ∧
      ∀ e∈A,e∉T → ∃ S⊆A,sparseRepresentativeHyperedge neighbors dom r S ∧ e∈S ∧ S.erase e⊆T

/-- Reduce the weighted representative theorem to its precise
topological premises on the concrete circuit/conflict hypergraph.
This does not assert either of the topological theorems. -/
theorem sparse_representatives_actual_hypergraph_topology_interface
    (groups : Finset G) (family : G → Finset E)
    (hDis : Set.PairwiseDisjoint (↑groups : Set G) family)
    (neighbors : E → Finset E) (hSym : ∀ a b,a∈neighbors b ↔ b∈neighbors a)
    (dom : I → Finset E) (r : I → Finset E → ℕ)
    (hm : ∀ i,∀ ⦃A B⦄,A⊆B → r i A≤r i B)
    (hs : ∀ i A B,r i (A∪B)+r i (A∩B)≤r i A+r i B)
    (hc : ∀ i A,r i A≤A.card)
    (hInh : ∀ i {A B : Finset E},A⊆B → r i B=B.card → r i A=A.card)
    (x : E → ℝ) (hx : ∀ e,0≤x e ∧ x e≤1)
    (hFeas : ∀ i F,F⊆dom i → rankLoad x F≤r i F)
    (D c : ℝ) (hD0 : 0≤D) (hc0 : 0≤c)
    (hD : ∀ e,rankLoad x (neighbors e)≤D)
    (hC : ∀ e,((Finset.univ.filter (fun i => e∈dom i)).card:ℝ)≤c)
    (hMass : ∀ j∈groups,2*(1+D+c)≤rankLoad x (family j))
    (connectivity : Finset E → ℕ → Prop)
    (hDomTopology : ∀ A m,
      (∀ T n,sparseFrugalDomination neighbors dom r A T n → m+n≤T.card) →
        connectivity A m)
    (hHallTopology : (∀ L⊆groups,connectivity (L.biUnion family) L.card) →
      ∃ S : Finset E,(∀ A⊆S,¬sparseRepresentativeHyperedge neighbors dom r A) ∧
        ∀ j∈groups,(S∩family j).card=1) :
    ∃ S : Finset E,
      (∀ a∈S,∀ b∈S,a≠b → a∉neighbors b) ∧
      (∀ i,r i (S∩dom i)=(S∩dom i).card) ∧
      (∀ j∈groups,(S∩family j).card=1) := by
  classical
  have hSeq (A T : Finset E) (n : ℕ) (h : sparseFrugalDomination neighbors dom r A T n) :
      n+n≤T.card ∧ ∀ e∈A,e∈T ∨ (∃ f∈T,e∈neighbors f) ∨
        (∃ i,e∈dom i ∧ e∈actualRankClosure (r i) (T∩dom i)) := by
    obtain ⟨es,hLen,hT,hF,_,hCover⟩ := h
    have hh := sparse_frugal_union_cardinal (∅ : Finset E) es hF
    rw [← hT,hLen,Finset.card_empty,zero_add] at hh
    exact ⟨by omega,sparse_representative_hyperedge_domination neighbors hSym dom r hm hs A T
      (fun e he hn => by obtain ⟨A,_,hAu,hE,hO⟩ := hCover e he hn; exact ⟨A,hAu,hE,hO⟩)⟩
  obtain ⟨S,hS,hRep⟩ := sparse_representatives_from_topological_connectivity family groups hDis
    neighbors dom r hm hs hc x hx hFeas D c hD0 hc0 hD hC hMass
    (sparseFrugalDomination neighbors dom r) connectivity hSeq hDomTopology _
    hHallTopology
  have h := (sparse_representative_hyperedge_free_iff neighbors dom r hc hInh S).mp hS
  exact ⟨S,h.1,h.2,hRep⟩

#print axioms sparse_frugal_union_cardinal
#print axioms sparse_representatives_actual_hypergraph_topology_interface
end
end MatroidBounds
