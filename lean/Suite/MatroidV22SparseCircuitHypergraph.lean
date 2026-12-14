import Suite.MatroidV10SparseRepresentativeInterface

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I : Type} [Fintype E] [DecidableEq E]

/-- An actual finite matroid circuit is a minimally rank-dependent set,
including loops if the residual matroid has any. -/
def sparseRankCircuit (r : Finset E → ℕ) (A : Finset E) : Prop :=
  r A<A.card ∧ ∀ T ⊂ A,r T=T.card

theorem sparse_dependent_has_circuit
    (r : Finset E → ℕ) (hc : ∀ S,r S≤S.card) (S : Finset E) (hS : r S<S.card) :
    ∃ A⊆S,sparseRankCircuit r A := by
  classical
  revert hS
  refine Finset.strongInductionOn S ?_
  intro S ih hS
  by_cases hDep : ∃ A⊂S,r A<A.card
  · obtain ⟨A,hAS,hd⟩ := hDep
    obtain ⟨T,hT,hcT⟩ := ih A hAS hd
    exact ⟨T,hT.trans hAS.1,hcT⟩
  · refine ⟨S,Finset.Subset.rfl,hS,?_⟩
    intro A hA
    exact le_antisymm (hc A) (le_of_not_gt (fun h => hDep ⟨A,hA,h⟩))

/-- Deleting one element from a circuit makes precisely its closure
witness. This is the matroid component of domination in Lemma 1. -/
theorem sparse_circuit_member_in_closure
    (r : Finset E → ℕ) (hm : ∀ ⦃U W⦄,U⊆W → r U≤r W)
    (hs : ∀ U W,r (U∪W)+r (U∩W)≤r U+r W)
    (A T : Finset E) (hA : sparseRankCircuit r A)
    (e : E) (he : e∈A) (hS : A.erase e⊆T) :
    e∈actualRankClosure r T := by
  classical
  have hEra : A.erase e⊂A := Finset.erase_ssubset he
  have hR := hA.2 _ hEra
  rw [Finset.card_erase_of_mem he] at hR
  have hPos := Finset.card_pos.mpr ⟨e,he⟩
  have hUp : r A≤r (A.erase e) := by have hh := hA.1; omega
  have hUnion : A∪T=insert e T := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_union.mp ha with ha|ha
      · by_cases h : a=e
        · exact Finset.mem_insert.mpr (Or.inl h)
        · exact Finset.mem_insert_of_mem (hS (Finset.mem_erase.mpr ⟨h,ha⟩))
      · exact Finset.mem_insert_of_mem ha
    · intro ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact Finset.mem_union_left _ he
      · exact Finset.mem_union_right _ ha
  have hI : A.erase e⊆A∩T := by
    intro v hv
    exact Finset.mem_inter.mpr ⟨Finset.erase_subset _ _ hv,hS hv⟩
  have hh := hs A T
  rw [hUnion] at hh
  have hm' := hm hI
  have hMon := hm (Finset.subset_insert e T)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

/-- Literal hyperedges consisting of either a conflict pair or a
matroid circuit. Singletons are allowed only when they are circuits. -/
def sparseRepresentativeHyperedge (neighbors : E → Finset E) (dom : I → Finset E)
    (r : I → Finset E → ℕ) (A : Finset E) : Prop :=
  (∃ a b : E,a≠b ∧ a∈neighbors b ∧ A={a,b}) ∨
    ∃ i,A⊆dom i ∧ sparseRankCircuit (r i) A

/-- A candidate set avoids the real conflict/circuit hyperedges exactly
when it has no conflict and is independent in every applicable matroid. -/
theorem sparse_representative_hyperedge_free_iff
    (neighbors : E → Finset E) (dom : I → Finset E) (r : I → Finset E → ℕ)
    (hc : ∀ i A,r i A≤A.card)
    (hInh : ∀ i {A B : Finset E},A⊆B → r i B=B.card → r i A=A.card)
    (S : Finset E) :
    (∀ A⊆S,¬sparseRepresentativeHyperedge neighbors dom r A) ↔
      (∀ a∈S,∀ b∈S,a≠b → a∉neighbors b) ∧ ∀ i,r i (S∩dom i)=(S∩dom i).card := by
  classical
  constructor
  · intro h
    refine ⟨fun a ha b hb hne hn => h {a,b} (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
      (Or.inl ⟨a,b,hne,hn,rfl⟩),?_⟩
    intro i
    apply le_antisymm (hc i _)
    apply le_of_not_gt
    intro hh
    obtain ⟨A,hA,hD⟩ := sparse_dependent_has_circuit (r i) (hc i) (S∩dom i) hh
    exact h A (hA.trans Finset.inter_subset_left) (Or.inr ⟨i,hA.trans Finset.inter_subset_right,hD⟩)
  · intro ⟨hGraph,hMat⟩ A hA hen
    rcases hen with ⟨a,b,hNe,hAdj,rfl⟩|⟨i,hDom,hDep⟩
    · exact hGraph a (hA (Finset.mem_insert_self _ _)) b (hA (by simp)) hNe hAdj
    · have hsub : A⊆S∩dom i := fun _ h => Finset.mem_inter.mpr ⟨hA h,hDom h⟩
      exact (not_lt_of_ge (le_of_eq (hInh i hsub (hMat i)).symm)) hDep.1

/-- Hyperedge domination used by the topology theorem really implies
the weighted graph-or-closure covering predicate; it is not assumed
as a separate matroid statement. -/
theorem sparse_representative_hyperedge_domination
    (neighbors : E → Finset E) (hSym : ∀ a b,a∈neighbors b ↔ b∈neighbors a)
    (dom : I → Finset E) (r : I → Finset E → ℕ)
    (hm : ∀ i,∀ ⦃U W⦄,U⊆W → r i U≤r i W)
    (hs : ∀ i U W,r i (U∪W)+r i (U∩W)≤r i U+r i W)
    (S T : Finset E)
    (hDom : ∀ e∈S,e∉T → ∃ A,sparseRepresentativeHyperedge neighbors dom r A ∧
      e∈A ∧ A.erase e⊆T) :
    ∀ e∈S,e∈T ∨ (∃ f∈T,e∈neighbors f) ∨
      (∃ i,e∈dom i ∧ e∈actualRankClosure (r i) (T∩dom i)) := by
  classical
  intro e he
  by_cases h : e∈T
  · exact Or.inl h
  · obtain ⟨A,hE,hA,hSub⟩ := hDom e he h
    rcases hE with ⟨a,b,hNe,hAdj,rfl⟩|⟨i,hD,hDep⟩
    · rcases Finset.mem_insert.mp hA with rfl|hh
      · exact Or.inr (Or.inl ⟨b,hSub (Finset.mem_erase.mpr ⟨Ne.symm hNe,by simp⟩),hAdj⟩)
      · obtain rfl := Finset.mem_singleton.mp hh
        exact Or.inr (Or.inl ⟨a,hSub (Finset.mem_erase.mpr ⟨hNe,by simp⟩),(hSym _ _).mp hAdj⟩)
    · exact Or.inr (Or.inr ⟨i,hD hA,
        sparse_circuit_member_in_closure (r i) (hm i) (hs i) A (T∩dom i) hDep e hA
          (fun a ha => Finset.mem_inter.mpr ⟨hSub ha,hD (Finset.erase_subset _ _ ha)⟩)⟩)

#print axioms sparse_dependent_has_circuit
#print axioms sparse_circuit_member_in_closure
#print axioms sparse_representative_hyperedge_free_iff
#print axioms sparse_representative_hyperedge_domination
end
end MatroidBounds
