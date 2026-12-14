import Suite.FKSCriticalSetup

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- An actual exact FKS law on single-edge deletions lifts to the original
labels, with zero usage of the removed label. -/
theorem deletion_safe_of_smaller (edges : E → Finset V) (he : ∀ e, (edges e).Nonempty)
    (h : ∀ e : E, GeneralFKS V {i : E // i ≠ e}) : DeletionSafe edges := by
  classical
  intro x hx e
  let K := {i : E // i ≠ e}
  let emb : K ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  let ed : K → Finset V := fun i => edges i.val
  let xx : K → ℝ := fun i => x i.val
  have hxx : Feasible ed xx := by
    refine ⟨fun i => hx.1 i.val, ?_⟩
    intro v
    change (∑ i ∈ (Finset.univ : Finset K).filter (fun i => v∈ed i), x (emb i)) ≤ 1
    rw [← Finset.sum_map]
    apply le_trans _ (hx.2 v)
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hx.1 i)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  obtain ⟨q,hq,hqm⟩ := h e ed (fun i => he i.val) xx hxx
  let sample (m : Finset K) := m.map emb
  refine ⟨pushWeights sample q,pushWeights_law edges sample q hq.1 hq.2.1 ?_,?_⟩
  · intro m hm i hi j hj hij
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hj
    exact hq.2.2 m hm a ha b hb (fun he => hij (congrArg emb he))
  · intro i
    rw [pushWeights_marginal]
    by_cases hi : i=e
    · subst i
      have hno (m : Finset K) : e∉sample m := by
        intro hm
        obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hm
        exact j.prop he
      simp [hno,eraseCoord]
    · let j : K := ⟨i,hi⟩
      have hm (m : Finset K) : i∈sample m ↔ j∈m := by
        constructor
        · intro hn
          obtain ⟨k,hk,he⟩ := Finset.mem_map.mp hn
          have hk' : k=j := emb.injective he
          rwa [hk'] at hk
        · intro hh
          exact Finset.mem_map.mpr ⟨j,hh,rfl⟩
      simp only [hm,eraseCoord,if_neg hi]
      change marginal q j = discount (edges i).card * x i
      exact hqm j

/-- Existence of a finite edge-labelled failure at cardinality n, with the
vertex labels fixed (empty edge families are allowed, empty edges are not). -/
def FailureAt (V : Type) [DecidableEq V] [Fintype V] (n : ℕ) : Prop :=
  ∃ (F : Type) (d : DecidableEq F) (f : Fintype F),
    letI := d
    letI := f
    Fintype.card F=n ∧
      ∃ edges : F → Finset V, (∀ e, (edges e).Nonempty) ∧
        ∃ x ∈ fracSet edges, discountMap edges x ∉ LawHull edges

theorem general_of_no_failureAt (V : Type) (F : Type)
    [DecidableEq V] [Fintype V] [DecidableEq F] [Fintype F]
    (h : ¬ FailureAt V (Fintype.card F)) : GeneralFKS V F := by
  classical
  intro edges he x hx
  by_contra hn
  refine h ⟨F,‹DecidableEq F›,‹Fintype F›,rfl,edges,he,x,?_,?_⟩
  · change Feasible edges x
    exact hx
  · exact hn

/-- Starting with any finite failure, select a smallest failing edge
cardinality and prove (rather than assume) edge-deletion safety. -/
theorem exists_deletion_safe_failure (edges : E → Finset V) (he : ∀ e, (edges e).Nonempty)
    (hfail : ∃ x ∈ fracSet edges, discountMap edges x ∉ LawHull edges) :
    ∃ (F : Type) (d : DecidableEq F) (f : Fintype F),
      letI := d
      letI := f
      ∃ subEdges : F → Finset V, (∀ e, (subEdges e).Nonempty) ∧
        (∃ x ∈ fracSet subEdges, discountMap subEdges x ∉ LawHull subEdges) ∧
        DeletionSafe subEdges := by
  classical
  have hn : ∃ n : ℕ, FailureAt V n :=
    ⟨Fintype.card E, E, ‹DecidableEq E›, ‹Fintype E›,rfl,edges,he,hfail⟩
  obtain ⟨F,d,f,hcard,sub,hsub,hbad⟩ := Nat.find_spec hn
  letI := d
  letI := f
  refine ⟨F,d,f,sub,hsub,hbad,deletion_safe_of_smaller sub hsub ?_⟩
  intro e
  apply general_of_no_failureAt
  apply Nat.find_min hn
  have hs : Fintype.card {i : F // i ≠ e} < Fintype.card F :=
    Fintype.card_subtype_lt (x := e) (fun h => h rfl)
  simpa only [hcard] using hs

#print axioms deletion_safe_of_smaller
#print axioms exists_deletion_safe_failure
end
end FKS
