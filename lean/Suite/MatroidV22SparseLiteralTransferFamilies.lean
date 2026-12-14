import Suite.MatroidV22SparseLiteralPartition

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

def sparsePrivateOrdinaryClient (r : C→Finset E→ℕ)
    (part : C→E→B) (ordinary : C×B→Prop) (P : Finset E) (f a : E) : Prop :=
  (sparseBlockedColors r P a).card=1 ∧ ∃ c,a∈sparseOrdinaryFiber part ordinary c f

/-- Assign each actual transferable private ordinary client to exactly
one of the groups to which its original retained contact is ≥ k/5. -/
theorem sparse_literal_transfer_families
    (r : C→Finset E→ℕ) (part : C→E→B) (ordinary : C×B→Prop)
    (P G : Finset E) (z : E→ℝ) (A : E→Finset E) (k : ℝ) :
    let eligible (a : E) := (∃ f∈P,sparsePrivateOrdinaryClient r part ordinary P f a) ∧
      ∃ g∈G,k/5≤rankLoad z (sparseOrdinaryNeighbors part ordinary a∩A g)
    ∃ T : E→Finset E,
      Set.PairwiseDisjoint (↑G : Set E) T ∧
      (∀ a,a∈G.biUnion T ↔ eligible a) ∧
      (∀ g∈G,∀ a∈T g,∃ c,a∈actualRankClosure (r c) P) ∧
      (∀ g∈G,∀ a∈T g,k/5≤rankLoad z (sparseOrdinaryNeighbors part ordinary a∩A g)) := by
  classical
  dsimp only
  let eligible (a : E) := (∃ f∈P,sparsePrivateOrdinaryClient r part ordinary P f a) ∧
      ∃ g∈G,k/5≤rankLoad z (sparseOrdinaryNeighbors part ordinary a∩A g)
  let select (a : E) : Option E := if h : eligible a then some h.2.choose else none
  let T (g : E) := Finset.univ.filter (fun a => select a=some g)
  have hSelect (g a : E) (ha : a∈T g) :
      eligible a ∧ g∈G ∧ k/5≤rankLoad z (sparseOrdinaryNeighbors part ordinary a∩A g) := by
    have hh : select a=some g := (Finset.mem_filter.mp ha).2
    unfold select at hh
    split at hh
    · rename_i he
      have hEq : he.2.choose=g := Option.some.inj hh
      have hs := he.2.choose_spec
      rw [hEq] at hs
      exact ⟨he,hs⟩
    · contradiction
  refine ⟨T,?_,?_,?_,fun g _ a ha => (hSelect g a ha).2.2⟩
  · intro g _ j _ hn
    change Disjoint (T g) (T j)
    exact Finset.disjoint_left.mpr (fun a hG hJ => hn
      (Option.some.inj ((Finset.mem_filter.mp hG).2.symm.trans (Finset.mem_filter.mp hJ).2)))
  · intro a
    constructor
    · intro ha
      obtain ⟨g,_,hG⟩ := Finset.mem_biUnion.mp ha
      exact (hSelect g a hG).1
    · intro he
      change eligible a at he
      have hG := he.2.choose_spec.1
      exact Finset.mem_biUnion.mpr ⟨_,hG,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [select,he]⟩⟩
  · intro g _ a ha
    obtain ⟨f,hf,hc⟩ := (hSelect g a ha).1.1
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (by rw [hc.1]; decide)
    exact ⟨c,(Finset.mem_filter.mp hc).2⟩

#print axioms sparse_literal_transfer_families
end
end MatroidBounds
