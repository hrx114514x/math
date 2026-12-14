import Suite.FKS

namespace FKS

open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def blockers (edges : E → Finset V) (s : Finset E) (e : E) : Finset E :=
  s.filter (fun f => ¬ Disjoint (edges e) (edges f))

def loss (edges : E → Finset V) (s : Finset E) (h : E → ℝ) (e : E) : ℝ :=
  (∑ g ∈ blockers edges s e, h g) - h e

def MaximalWeight (edges : E → Finset V) (h : E → ℝ) (s : Finset E) : Prop :=
  Matching edges s ∧ ∀ t, Matching edges t → (∑ e ∈ t, h e) ≤ (∑ e ∈ s, h e)

theorem matching_exchange (edges : E → Finset V) (s i : Finset E)
    (hs : Matching edges s) (hi : Matching edges i) :
    Matching edges ((s \ i.biUnion (blockers edges s)) ∪ i) := by
  intro e he f hf hne
  rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
  · exact hs e (Finset.mem_sdiff.mp he).1 f (Finset.mem_sdiff.mp hf).1 hne
  · apply Disjoint.symm
    by_contra h
    exact (Finset.mem_sdiff.mp he).2
      (Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1,h⟩⟩)
  · by_contra h
    exact (Finset.mem_sdiff.mp hf).2
      (Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hf).1,h⟩⟩)
  · exact hi e he f hf hne

/-- Inserting any disjoint set cannot gain total weight over its union of blockers. -/
theorem optimum_exchange_bound (edges : E → Finset V) (h : E → ℝ)
    (s i : Finset E) (hedge : ∀ e, (edges e).Nonempty)
    (hs : MaximalWeight edges h s) (hi : Matching edges i) :
    (∑ e ∈ i, h e) ≤ ∑ e ∈ i.biUnion (blockers edges s), h e := by
  let u := i.biUnion (blockers edges s)
  have hu : u ⊆ s := by
    intro f hf
    obtain ⟨e,_,hfe⟩ := Finset.mem_biUnion.mp hf
    exact (Finset.mem_filter.mp hfe).1
  have hdisj : Disjoint (s \ u) i := by
    apply Finset.disjoint_left.mpr
    intro e hes hei
    obtain ⟨v,hv⟩ := hedge e
    apply (Finset.mem_sdiff.mp hes).2
    exact Finset.mem_biUnion.mpr ⟨e,hei,Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hes).1,fun hdis => Finset.disjoint_left.mp hdis hv hv⟩⟩
  have h := hs.2 ((s \ u) ∪ i) (matching_exchange edges s i hs.1 hi)
  rw [Finset.sum_union hdisj, ← Finset.sum_sdiff hu] at h
  linarith

theorem sum_union_le_nonneg (h : E → ℝ) (hh : ∀ e, 0 ≤ h e)
    (a b : Finset E) : (∑ e ∈ a ∪ b, h e) ≤ (∑ e ∈ a, h e) + ∑ e ∈ b, h e := by
  have hsets : (a \ b) ∪ b = a ∪ b := by
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (a \ b) b := Finset.disjoint_left.mpr
    (fun _ he hb => (Finset.mem_sdiff.mp he).2 hb)
  rw [← hsets, Finset.sum_union hdisj]
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    (fun e _ _ => hh e)) _

theorem sum_biUnion_le_nonneg {J : Type} [DecidableEq J] (i : Finset J)
    (b : J → Finset E) (h : E → ℝ) (hh : ∀ e, 0 ≤ h e) :
    (∑ e ∈ i.biUnion b, h e) ≤ ∑ j ∈ i, ∑ e ∈ b j, h e := by
  induction i using Finset.induction_on with
  | empty => simp
  | insert j i hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    exact (sum_union_le_nonneg h hh (b j) (i.biUnion b)).trans (add_le_add_left ih _)

/-- The exact client inequality of Section 6: a common blocker is charged
once in the union, not once to every disjoint client. -/
theorem shared_blocker_clients (edges : E → Finset V) (h : E → ℝ) (s i : Finset E)
    (f : E) (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 ≤ h e)
    (hs : MaximalWeight edges h s) (hi : Matching edges i) (hin : i.Nonempty)
    (hf : ∀ e ∈ i, f ∈ blockers edges s e) :
    (∑ e ∈ i, (h f - loss edges s h e)) ≤ h f := by
  let b := blockers edges s
  let u := i.biUnion b
  have hu : f ∈ u := by
    obtain ⟨e,he⟩ := hin
    exact Finset.mem_biUnion.mpr ⟨e,he,hf e he⟩
  have hsets : i.biUnion (fun e => (b e).erase f) = u.erase f := by
    ext e; simp only [u, Finset.mem_biUnion,Finset.mem_erase]
    constructor
    · rintro ⟨a,ha,hne,he⟩
      exact ⟨hne,a,ha,he⟩
    · rintro ⟨hne,a,ha,he⟩
      exact ⟨a,ha,hne,he⟩
  have huBound := sum_biUnion_le_nonneg i (fun e => (b e).erase f) h hh
  rw [hsets] at huBound
  have huEq := Finset.sum_erase_add u h hu
  have hOpt : (∑ e ∈ i, h e) ≤ ∑ e ∈ u, h e := optimum_exchange_bound edges h s i hedge hs hi
  have hsum : (∑ e ∈ i, (h f - loss edges s h e)) =
      (∑ e ∈ i, h e) - ∑ e ∈ i, ∑ g ∈ (b e).erase f, h g := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e he
    have hEq := Finset.sum_erase_add (b e) h (hf e he)
    change h f - ((∑ g ∈ b e, h g) - h e) = _
    linarith
  rw [hsum]
  linarith only [huBound,huEq,hOpt]

/-- Two clients retained as strict and weak (strict or tied) cannot be
disjoint. This is the pairwise part of the pivot-clique construction. -/
theorem strict_meets_weak_client (edges : E → Finset V) (h : E → ℝ)
    (s : Finset E) (f a b : E)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 ≤ h e)
    (hs : MaximalWeight edges h s)
    (hfa : f ∈ blockers edges s a) (hfb : f ∈ blockers edges s b)
    (ha : 2*loss edges s h a < h f) (hb : 2*loss edges s h b ≤ h f) :
    ¬ Disjoint (edges a) (edges b) := by
  intro hd
  have hne : a ≠ b := by
    intro he
    subst b
    obtain ⟨v,hv⟩ := hedge a
    exact Finset.disjoint_left.mp hd hv hv
  let i : Finset E := {a,b}
  have hi : Matching edges i := by
    intro p hp q hq hneq
    change p ∈ ({a,b} : Finset E) at hp
    change q ∈ ({a,b} : Finset E) at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · contradiction
    · exact hd
    · exact hd.symm
    · contradiction
  have hiff : ∀ e ∈ i, f ∈ blockers edges s e := by
    intro e he
    change e ∈ ({a,b} : Finset E) at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hfa
    · exact hfb
  have hnon : i.Nonempty := ⟨a, by simp [i]⟩
  have hmain := shared_blocker_clients edges h s i f hedge hh hs hi hnon hiff
  have hm : a ∉ ({b} : Finset E) := by simp [hne]
  simp only [i, Finset.sum_insert hm, Finset.sum_singleton] at hmain
  linarith only [ha,hb,hmain]

theorem matching_subset {edges : E → Finset V} {a b : Finset E}
    (h : a ⊆ b) (hb : Matching edges b) : Matching edges a := by
  intro e he f hf hne
  exact hb e (h he) f (h hf) hne

/-- Equality of the two orientations' weights on a component interface.
The two closure hypotheses say that every link touching one of the
chosen sides stays within the other chosen side. -/
theorem closed_component_equal_weights (edges : E → Finset V) (h : E → ℝ)
    (s t a b : Finset E)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 ≤ h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (ha : a ⊆ s) (hb : b ⊆ t)
    (hsa : a.biUnion (blockers edges t) ⊆ b)
    (htb : b.biUnion (blockers edges s) ⊆ a) :
    (∑ e ∈ a, h e) = ∑ e ∈ b, h e := by
  apply le_antisymm
  · exact (optimum_exchange_bound edges h t a hedge ht (matching_subset ha hs.1)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsa (fun e _ _ => hh e))
  · exact (optimum_exchange_bound edges h s b hedge hs (matching_subset hb ht.1)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg htb (fun e _ _ => hh e))

end
end FKS
