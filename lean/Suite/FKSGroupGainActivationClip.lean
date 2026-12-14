import Suite.FKSGroupGainClipExternal

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E J : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq J] [Fintype J]

/-- When disjoint actual partition bins have designated centers, the
rank-two-client mass of the bins whose centers lie on an edge is
bounded by that edge's high blocker mass. Center-avoiding membership
can cost another unit, since it occurs in at most one bin. -/
theorem gain_activation_clip_tagged_bound (ed : E→Finset V) (H : Finset E)
    (z w : E→ℝ)
    (part clients avoid : J→Finset E) (center : J→V)
    (hpart : Set.PairwiseDisjoint (Set.univ : Set J) part)
    (hClient : ∀ j,clients j⊆part j) (hAvoid : ∀ j,avoid j⊆part j)
    (hCH : ∀ j,clients j⊆H)
    (hCenter : ∀ j e,e∈clients j→center j∈ed e)
    (hw : ∀ e∈H,0≤w e ∧ w e≤z e)
    (hP : ∀ j,(∑ e∈clients j,w e)≤1) :
    (∑ j,(∑ e∈clients j,w e)*
        (∑ f∈H,(z f-w f)*((if center j∈ed f then (1:ℝ) else 0)+
          (if f∈avoid j then 1 else 0))))≤gainClipD ed H z w := by
  classical
  let u (j : J) := ∑ e∈clients j,w e
  let d (f : E) := z f-w f
  have hU0 (j : J) : 0≤u j := Finset.sum_nonneg (fun e he => (hw e (hCH j he)).1)
  have hCenterBound (f : E) :
      (∑ j,if center j∈ed f then u j else 0)≤gainBlockerLoad ed H z f := by
    let C : Finset J := Finset.univ.filter (fun j => center j∈ed f)
    have HD : Set.PairwiseDisjoint (C : Set J) clients := by
      intro j hj k hk hne
      exact (hpart (Set.mem_univ j) (Set.mem_univ k) hne).mono (hClient j) (hClient k)
    have HS : C.biUnion clients⊆blockers ed H f := by
      intro e he
      obtain ⟨j,hj,hje⟩ := Finset.mem_biUnion.mp he
      have hfC := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨hCH j hje,?_⟩
      intro H
      exact (Finset.disjoint_left.mp H) hfC (hCenter j e hje)
    rw [← Finset.sum_filter]
    change (∑ j∈C,∑ e∈clients j,w e)≤_
    rw [← Finset.sum_biUnion HD]
    exact (Finset.sum_le_sum_of_subset_of_nonneg HS
      (fun e he _ => (hw e (Finset.mem_filter.mp he).1).1)).trans
        (Finset.sum_le_sum (fun e he => (hw e (Finset.mem_filter.mp he).1).2))
  have hAvoidBound (f : E) : (∑ j,if f∈avoid j then u j else 0)≤1 := by
    by_cases Hn : ∃ j,f∈avoid j
    · obtain ⟨j,hj⟩ := Hn
      have HE (k : J) : f∈avoid k ↔ k=j := by
        constructor
        · intro hk
          by_contra Hne
          exact (Finset.disjoint_left.mp (hpart (Set.mem_univ k) (Set.mem_univ j) Hne))
            (hAvoid k hk) (hAvoid j hj)
        · rintro rfl
          exact hj
      simp_rw [HE]
      simpa [u] using hP j
    · have HE (j : J) : f∉avoid j := fun h => Hn ⟨j,h⟩
      simp [HE]
  have HE :
      (∑ j,u j*(∑ f∈H,d f*((if center j∈ed f then (1:ℝ) else 0)+(if f∈avoid j then 1 else 0)))) =
      ∑ f∈H,d f*((∑ j,if center j∈ed f then u j else 0)+(∑ j,if f∈avoid j then u j else 0)) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro j _
    by_cases HC : center j∈ed f <;> by_cases HA : f∈avoid j <;> simp [HC,HA] <;> ring
  rw [HE]
  apply Finset.sum_le_sum
  intro f hf
  exact mul_le_mul_of_nonneg_left (by
    rw [add_comm 1]
    exact add_le_add (hCenterBound f) (hAvoidBound f)) (sub_nonneg.mpr (hw f hf).2)

/-- Including the manuscript's inverse-activation elasticity factor
26 preserves the summed 26 D′ bound. -/
theorem gain_activation_clip_26 (ed : E→Finset V) (H : Finset E)
    (z w : E→ℝ) (part clients avoid : J→Finset E) (center : J→V)
    (hpart : Set.PairwiseDisjoint (Set.univ : Set J) part)
    (hClient : ∀ j,clients j⊆part j) (hAvoid : ∀ j,avoid j⊆part j)
    (hCH : ∀ j,clients j⊆H) (hCenter : ∀ j e,e∈clients j→center j∈ed e)
    (hw : ∀ e∈H,0≤w e ∧ w e≤z e) (hP : ∀ j,(∑ e∈clients j,w e)≤1) :
    (∑ j,26*(∑ e∈clients j,w e)*
        (∑ f∈H,(z f-w f)*((if center j∈ed f then (1:ℝ) else 0)+
          (if f∈avoid j then 1 else 0))))≤26*gainClipD ed H z w := by
  simp_rw [mul_assoc (26:ℝ),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (gain_activation_clip_tagged_bound ed H z w part clients avoid center
      hpart hClient hAvoid hCH hCenter hw hP) (by norm_num)

#print axioms gain_activation_clip_26
end
end FKS
