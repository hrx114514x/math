import Suite.FKSGroupGraph

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- A pivot smaller than the number of retained two-edge leaves must
contain the star center; otherwise the clique forces it to contain all
distinct leaves. Incidence independence ensures distinct leaves. -/
theorem labelled_small_pivot_contains_center
    {edges : E → Finset V} {h : E → ℝ} {s : Finset E}
    (a : BlockerAssignment edges h s) (c : E → Option V)
    (f : E) (C : Finset E) (center : V) (leaf : E → V)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence edges v e))
    (hf : f ∈ s) (hrank : (edges f).card < C.card)
    (hee : ∀ e ∈ C, edges e = {center,leaf e})
    (hlab : ∀ e ∈ C, a.partLabel c e = Sum.inl f) :
    center ∈ edges f := by
  classical
  by_contra H
  have hp := a.partLabel_pivot c hedge hh hs.1 hf
  have hc := a.retained_partition c hedge hh hs
  have hsub : C.image leaf ⊆ edges f := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨p,hp'⟩ := hc e f ((hlab e he).trans hp.symm)
    obtain ⟨hpe,hpf⟩ := Finset.mem_inter.mp hp'
    have hp'' : p = center ∨ p = leaf e := by simpa [hee e he] using hpe
    rcases hp'' with rfl | rfl
    · exact (H hpf).elim
    · exact hpf
  have hi : Set.InjOn leaf (C : Set E) := by
    intro e he g hg h
    apply hli.injective
    funext v
    simp [incidence,hee e he,hee g hg,h]
  have Hz := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi] at Hz
  exact (not_le_of_gt hrank) Hz

/-- All two-edges in such a retained active star lie on the literal
component's ground union; the center lies in the outgoing pivot and each
leaf is covered in the incoming side. -/
theorem active_small_labelled_star_ground
    {edges : E → Finset V} {h : E → ℝ} {s : Finset E}
    (assign : BlockerAssignment edges h s) (c : E → Option V)
    (t a b : Finset E) (f : E) (C : Finset E) (center : V) (leaf : E → V)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence edges v e))
    (ha : a ⊆ s) (hb : b ⊆ t)
    (hasa : a.biUnion (blockers edges t) ⊆ b)
    (hbsb : b.biUnion (blockers edges s) ⊆ a)
    (hf : f ∈ a) (hrank : (edges f).card < C.card)
    (hee : ∀ e ∈ C, edges e = {center,leaf e})
    (hlab : ∀ e ∈ C, assign.partLabel c e = Sum.inl f)
    (hmiss : ∀ g ∈ t, center ∉ edges g) :
    center ∈ edges f ∧ ∀ e ∈ C, edges e ⊆ (a.biUnion edges) ∪ (b.biUnion edges) := by
  classical
  have hc := labelled_small_pivot_contains_center assign c f C center leaf hedge hh hs hli (ha hf) hrank hee hlab
  refine ⟨hc,fun e he v hv => ?_⟩
  have Hv : v = center ∨ v = leaf e := by simpa [hee e he] using hv
  rcases Hv with rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨f,hf,hc⟩)
  · obtain ⟨g,hg,_⟩ := assign.label_active_leaf_cover c t a b e f center (leaf e)
      hedge hh hs ht ha hb hasa hbsb hf (hlab e he) (hee e he) hmiss
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g,hg.1.1,hg.1.2⟩)

/-- The first actual six-leaf exception of Section 8: a common component
of total rank at most 14 and at least five distinct links cannot have
active six-leaf stars at small pivots in both orientations. -/
theorem actual_two_six_stars_excluded
    (edges : E → Finset V) (h : E → ℝ) (s t a b : Finset E)
    (assS : BlockerAssignment edges h s) (assT : BlockerAssignment edges h t)
    (cs ct : E → Option V) (f g : E) (X Y : Finset E)
    (cS cT : V) (lS lT : E → V)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight edges h s) (ht : MaximalWeight edges h t)
    (hli : LinearIndependent ℝ (fun e : E => fun v : V => incidence edges v e))
    (ha : a ⊆ s) (hb : b ⊆ t)
    (hasa : a.biUnion (blockers edges t) ⊆ b)
    (hbsb : b.biUnion (blockers edges s) ⊆ a)
    (hf : f ∈ a) (hg : g ∈ b)
    (hsmallS : (edges f).card ≤ 3) (hsmallT : (edges g).card ≤ 3)
    (hX : 6 ≤ X.card) (hY : 6 ≤ Y.card)
    (hXtwo : ∀ e ∈ X, (edges e).card = 2 ∧ edges e = {cS,lS e})
    (hYtwo : ∀ e ∈ Y, (edges e).card = 2 ∧ edges e = {cT,lT e})
    (hXlab : ∀ e ∈ X, assS.partLabel cs e = Sum.inl f)
    (hYlab : ∀ e ∈ Y, assT.partLabel ct e = Sum.inl g)
    (hXS : ∀ e ∈ t, cS ∉ edges e) (hYT : ∀ e ∈ s, cT ∉ edges e)
    (hrank : (∑ e ∈ a, (edges e).card)+(∑ e ∈ b, (edges e).card) ≤ 14)
    (hlinks : 5 ≤ (componentLinks edges a b).card) :
    False := by
  classical
  obtain ⟨hcS,hXX⟩ := active_small_labelled_star_ground assS cs t a b f X cS lS
    hedge hh hs ht hli ha hb hasa hbsb hf (by omega) (fun e he => (hXtwo e he).2) hXlab hXS
  obtain ⟨hcT,hYY⟩ := active_small_labelled_star_ground assT ct s b a g Y cT lT
    hedge hh ht hs hli hb ha hbsb hasa hg (by omega) (fun e he => (hYtwo e he).2) hYlab hYT
  have hne : cS ≠ cT := fun H => hXS g (hb hg) (H.symm ▸ hcT)
  have hcard := linked_matching_ground_limit edges a b (matching_subset ha hs.1) (matching_subset hb ht.1)
  apply two_six_leaf_stars_not_on_nine edges X Y cS cT ((a.biUnion edges) ∪ (b.biUnion edges))
    hli hne hX hY (by omega)
  · intro e he
    exact ⟨(hXtwo e he).1,by simp [(hXtwo e he).2]⟩
  · intro e he
    exact ⟨(hYtwo e he).1,by simp [(hYtwo e he).2]⟩
  · intro e he
    rcases Finset.mem_union.mp he with H | H
    · exact hXX e H
    · rw [Finset.union_comm]
      exact hYY e H

#print axioms labelled_small_pivot_contains_center
#print axioms active_small_labelled_star_ground
#print axioms actual_two_six_stars_excluded
end
end FKS
