import Suite.MatroidV22SparseLiteralPressureLocal

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C : Type} [Fintype E] [Fintype C] [DecidableEq E] [DecidableEq C]

/-- Sort the actual unblocked assignment into equal- and lower-price
families, retaining every original A_g. -/
theorem sparse_literal_assigned_price_partition
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r) (P G : Finset E)
    (A : E→Finset E) (q : E→ℝ)
    (hFree : ∀ g∈G,∀ a∈A g,∀ c,finiteContractRank (r c) P {a}=1)
    (hEq : ∀ g∈G,∀ a∈A g,q a=q g)
    (p : E→E→ℝ) (σ : E→Option E) (k : ℝ)
    (hAssign : ∀ e,(∀ c,finiteContractRank (r c) P {e}=1) →
      ∃ g∈G,σ e=some g ∧ 3*k/5<p g e ∧ q e≤q g)
    (hSelf : ∀ g∈G,∀ a∈A g,σ a=some g) :
    ∃ Q B : E→Finset E,
      (Finset.univ\sparseLiteralClosure r P)=G.biUnion (fun g => Q g∪B g) ∧
      Set.PairwiseDisjoint (↑G : Set E) (fun g => Q g∪B g) ∧
      (∀ g∈G,Disjoint (Q g) (B g)) ∧
      (∀ g∈G,A g⊆Q g) ∧
      (∀ g a,a∈Q g → q a=q g) ∧
      (∀ g a,a∈B g → q a<q g) ∧
      (∀ g a,a∈Q g∪B g → (∀ c,finiteContractRank (r c) P {a}=1) ∧ σ a=some g ∧ 3*k/5<p g a) := by
  classical
  let U := sparseLiteralClosure r P
  let O := (Finset.univ : Finset E)\U
  let R (g : E) := O.filter (fun e => σ e=some g)
  let Q (g : E) := (R g).filter (fun e => q e=q g)
  let B (g : E) := (R g).filter (fun e => q e<q g)
  have hOut (e : E) : e∈O ↔ ∀ c,finiteContractRank (r c) P {e}=1 := by
    constructor
    · intro he c
      apply (sparse_contract_singleton_free_iff r hr c P e).mpr
      intro hh
      exact (Finset.mem_sdiff.mp he).2
        (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩⟩)
    · intro he
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro hh
      obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hh
      exact (sparse_contract_singleton_free_iff r hr c P e).mp (he c) (Finset.mem_filter.mp hc).2
  have hPrice (g a : E) (ha : a∈R g) : 3*k/5<p g a ∧ q a≤q g := by
    have hA := Finset.mem_filter.mp ha
    obtain ⟨j,hj,hσ,hC,hP⟩ := hAssign a ((hOut a).mp hA.1)
    have h := Option.some.inj (hσ.symm.trans hA.2)
    subst j
    exact ⟨hC,hP⟩
  have hUn (g : E) : Q g∪B g=R g := by
    ext e
    simp only [Q,B,Finset.mem_union,Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      rcases (hPrice g e h).2.lt_or_eq with hlt|heq
      · exact Or.inr ⟨h,hlt⟩
      · exact Or.inl ⟨h,heq⟩
  refine ⟨Q,B,?_,?_,?_,?_,?_,?_,?_⟩
  · ext e
    constructor
    · intro he
      obtain ⟨g,hg,hs,_,_⟩ := hAssign e ((hOut e).mp he)
      exact Finset.mem_biUnion.mpr ⟨g,hg,by rw [hUn g]; exact Finset.mem_filter.mpr ⟨he,hs⟩⟩
    · intro he
      obtain ⟨g,_,hG⟩ := Finset.mem_biUnion.mp he
      rw [hUn g] at hG
      exact (Finset.mem_filter.mp hG).1
  · intro g _ j _ hn
    change Disjoint (Q g∪B g) (Q j∪B j)
    rw [hUn g,hUn j]
    exact Finset.disjoint_left.mpr (fun e hg hj => hn
      (Option.some.inj ((Finset.mem_filter.mp hg).2.symm.trans (Finset.mem_filter.mp hj).2)))
  · intro g _
    exact Finset.disjoint_left.mpr (fun e he hb => by
      have h1 : q e=q g := (Finset.mem_filter.mp he).2
      have h2 : q e<q g := (Finset.mem_filter.mp hb).2
      rw [h1] at h2
      exact (lt_irrefl _) h2)
  · intro g hg e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hOut e).mpr (hFree g hg e he),hSelf g hg e he⟩,hEq g hg e he⟩
  · exact fun g a ha => (Finset.mem_filter.mp ha).2
  · exact fun g a ha => (Finset.mem_filter.mp ha).2
  · intro g a ha
    rw [hUn g] at ha
    have hh := Finset.mem_filter.mp ha
    exact ⟨(hOut a).mp hh.1,hh.2,(hPrice g a ha).1⟩

#print axioms sparse_literal_assigned_price_partition
end
end MatroidBounds
