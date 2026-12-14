import Suite.MatroidV22SparseLiteralSlackIdentity

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E C B : Type} [Fintype E] [Fintype C] [Fintype B]
  [DecidableEq E] [DecidableEq C] [DecidableEq B] [Nonempty C]

/-- Original input model, including actual local rank-one sparsity. -/
structure SparseRainbowModel (E C B : Type) [Fintype E] [Fintype C] [Fintype B]
    [DecidableEq E] [DecidableEq B] where
  r : C→Finset E→ℕ
  hr : FiniteRankAxioms r
  part : C→E→B
  loc : C×B→Finset E→ℕ
  sum : ∀ c T,r c T=∑ b : B,loc (c,b) (T.filter (fun e => part c e=b))
  zero : ∀ p,loc p ∅=0
  mono : ∀ p,∀ ⦃S T⦄,S⊆T → loc p S≤loc p T
  submod : ∀ p S T,loc p (S∪T)+loc p (S∩T)≤loc p S+loc p T
  card : ∀ p T,loc p T≤T.card
  sparse : ∀ a : E,((Finset.univ.filter (fun p : C×B =>
        part p.1 a=p.2 ∧ ¬sparseActualOrdinary part loc p)).card:ℝ)≤(Fintype.card C:ℝ)/100

/-- Sparse direct sums are closed under deletion of a ground label,
including the exact per-label exceptional-incidence bound. -/
def SparseRainbowModel.erase (M : SparseRainbowModel E C B) (e : E) :
    SparseRainbowModel {a : E // a≠e} C B := by
  classical
  let F := {a : E // a≠e}
  let em := deleteEmbedding e
  let p (c : C) (a : F) := M.part c a.val
  let L (i : C×B) (S : Finset F) := M.loc i (S.map em)
  refine ⟨deleteRanks M.r e,M.hr.forDeletion e,p,L,?_,?_,?_,?_,?_,?_⟩
  · intro c S
    unfold deleteRanks
    rw [M.sum]
    apply Finset.sum_congr rfl
    intro b _
    unfold L
    congr 1
    ext a
    simp only [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hj'⟩
      exact ⟨j,⟨hj,hj'⟩,rfl⟩
    · rintro ⟨j,⟨hj,hj'⟩,rfl⟩
      exact ⟨⟨j,hj,rfl⟩,hj'⟩
  · intro i; simpa [L] using M.zero i
  · exact fun i _ _ h => M.mono i (Finset.map_subset_map.mpr h)
  · intro i A B
    simpa [L,Finset.map_union,Finset.map_inter] using M.submod i (A.map em) (B.map em)
  · intro i A
    simpa [L] using M.card i (A.map em)
  · intro a
    have hS : (Finset.univ.filter (fun i : C×B => p i.1 a=i.2 ∧ ¬sparseActualOrdinary p L i))⊆
        Finset.univ.filter (fun i : C×B => M.part i.1 a.val=i.2 ∧ ¬sparseActualOrdinary M.part M.loc i) := by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,?_⟩
      intro ho
      apply h.2
      change L i ((Finset.univ : Finset F).filter (fun a => p i.1 a=i.2))≤1
      apply (M.mono i ?_).trans ho
      intro b hb
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
    exact (by exact_mod_cast Finset.card_le_card hS :
      ((Finset.univ.filter (fun i : C×B => p i.1 a=i.2 ∧ ¬sparseActualOrdinary p L i)).card:ℝ)≤_).trans
      (M.sparse a.val)

#print axioms SparseRainbowModel.erase
end
end MatroidBounds
