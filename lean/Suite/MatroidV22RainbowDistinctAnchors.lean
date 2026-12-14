import Suite.MatroidV10SparseResidualActual
import Suite.MatroidV10OneThirdPairFeasible

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E C : Type} [DecidableEq E] [DecidableEq C]

/-- Actual two-for-one exchange in rainbow §2. Two equal-price single
blocker clients for one pivot, with distinct anchors, must collide in
a different color after contracting the selected set. -/
theorem sparse_rainbow_distinct_anchors_meet
    (r : C→Finset E→ℕ) (hr : FiniteRankAxioms r)
    (S : Finset E) (hS : commonRankIndependent r S)
    (q : E→ℝ) (hOpt : ∀ T,commonRankIndependent r T → rankLoad q T≤rankLoad q S)
    (f a b : E) (hf : f∈S) (ha : a∉S) (hb : b∉S) (hab : a≠b)
    (hqa : q a=q f) (hqb : 0<q b)
    (i j : C) (hij : i≠j)
    (hi : realParallel (r i) f a) (hj : realParallel (r j) f b)
    (haFree : ∀ c,c≠i → r c (insert a S)=r c S+1)
    (hbFree : ∀ c,c≠j → r c (insert b S)=r c S+1) :
    ∃ c,c≠i ∧ c≠j ∧ finiteContractRank (r c) S {a,b}≤1 := by
  classical
  apply Classical.byContradiction
  intro hn
  have hFeas : commonRankIndependent r (insert a (insert b (S\{f}))) := by
    apply one_third_pair_replacement_feasible r hr S {f} hS a b ha hb hab
    intro c
    by_cases h : c=i
    · subst c
      exact Or.inr (Or.inl ⟨f,hf,Finset.mem_singleton_self _,hi,hbFree i hij⟩)
    by_cases h' : c=j
    · subst c
      exact Or.inr (Or.inr (Or.inl ⟨f,hf,Finset.mem_singleton_self _,hj,haFree j h⟩))
    · apply Or.inl
      have hL : ¬finiteContractRank (r c) S {a,b}≤1 := fun hh => hn ⟨c,h,h',hh⟩
      have hs (D : Finset E) : {a,b}∪D=insert a (insert b D) := by
        ext e
        simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
        tauto
      unfold finiteContractRank at hL
      rw [hs] at hL
      have hU := hr.step c (insert b S) a
      have hB := hbFree c h'
      omega
  have hQ := hOpt _ hFeas
  have hbs : b∉S\{f} := fun h => hb (Finset.mem_sdiff.mp h).1
  have has : a∉insert b (S\{f}) := by simp [hab,ha]
  have h := Finset.sum_sdiff (f := q) (Finset.singleton_subset_iff.mpr hf)
  unfold rankLoad at hQ
  rw [Finset.sum_insert has,Finset.sum_insert hbs,hqa] at hQ
  rw [Finset.sum_singleton] at h
  linarith only [hQ,h,hqb]

#print axioms sparse_rainbow_distinct_anchors_meet
end
end MatroidBounds
