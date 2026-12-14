import Suite.FKSSamplingBoundaryAverage

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def nontrivialLinkCount (ed : E→Finset V) (a b : Finset E) : ℝ :=
  ∑ C∈(listedMatchingComponents ed a b).filter
    (fun C=>3≤(actualComponentVertices ed a b C).card),
    ((actualComponentLinks ed a b C).card:ℝ)

theorem selected_link_not_isolated_count (ed : E→Finset V) (a b : Finset E)
    (e : ↥a) (f : ↥b)
    (hEdge : matchingLinkAdj ed a b (.inl e) (.inr f))
    (hOther :
      (∃ g : ↥b, g≠f ∧ matchingLinkAdj ed a b (.inl e) (.inr g)) ∨
      (∃ g : ↥a, g≠e ∧ matchingLinkAdj ed a b (.inl g) (.inr f))) :
    1≤nontrivialLinkCount ed a b := by
  classical
  let C := linkComponentMk ed a b (.inl e)
  let U := actualComponentVertices ed a b C
  have hC : C∈listedMatchingComponents ed a b :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hL : (e,f)∈actualComponentLinks ed a b C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEdge⟩,rfl⟩
  have hE : (Sum.inl e : ↥a ⊕ ↥b)∈U := (actualComponentLinks_endpoints ed a b C _ hL).1
  have hF : (Sum.inr f : ↥a ⊕ ↥b)∈U := (actualComponentLinks_endpoints ed a b C _ hL).2
  have h3 : 3≤U.card := by
    rcases hOther with ⟨g,hne,hAdj⟩|⟨g,hne,hAdj⟩
    · have hG : (Sum.inr g : ↥a ⊕ ↥b)∈U := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Quot.sound hAdj).symm⟩
      let Q : Finset (↥a ⊕ ↥b) := {Sum.inl e,Sum.inr f,Sum.inr g}
      have hQ : Q⊆U := by
        intro w hw
        simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hw
        rcases hw with rfl|rfl|rfl
        all_goals assumption
      have HC : Q.card=3 := by
        simp [Q,Finset.card_insert_of_not_mem,Finset.card_pair,hne.symm]
      rw [← HC]
      exact Finset.card_le_card hQ
    · have hG : (Sum.inl g : ↥a ⊕ ↥b)∈U :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Quot.sound hAdj).trans (Quot.sound hEdge).symm⟩
      let Q : Finset (↥a ⊕ ↥b) := {Sum.inr f,Sum.inl e,Sum.inl g}
      have hQ : Q⊆U := by
        intro w hw
        simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hw
        rcases hw with rfl|rfl|rfl
        all_goals assumption
      have HC : Q.card=3 := by
        simp [Q,Finset.card_insert_of_not_mem,Finset.card_pair,hne.symm]
      rw [← HC]
      exact Finset.card_le_card hQ
  have hOne : (1:ℝ)≤(actualComponentLinks ed a b C).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_,hL⟩
  unfold nontrivialLinkCount
  exact hOne.trans (Finset.single_le_sum (f:=fun D => ((actualComponentLinks ed a b D).card:ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_filter.mpr ⟨hC,h3⟩))

/-- A true adjacent pair is either its full two-vertex component, or
certifiably contributes a link of a nontrivial component. -/
theorem selected_link_classification (ed : E→Finset V) (a b : Finset E)
    (e f : E) (he : e∈a) (hf : f∈b) (hEF : ¬Disjoint (ed e) (ed f)) :
    (blockers ed a f={e} ∧ blockers ed b e={f}) ∨
      1≤nontrivialLinkCount ed a b := by
  classical
  have heB : e∈blockers ed a f :=
    Finset.mem_filter.mpr ⟨he,by simpa [disjoint_comm] using hEF⟩
  have hfB : f∈blockers ed b e := Finset.mem_filter.mpr ⟨hf,hEF⟩
  by_cases H1 : blockers ed a f⊆{e}
  · by_cases H2 : blockers ed b e⊆{f}
    · exact Or.inl ⟨Finset.Subset.antisymm H1 (Finset.singleton_subset_iff.mpr heB),
        Finset.Subset.antisymm H2 (Finset.singleton_subset_iff.mpr hfB)⟩
    · obtain ⟨g,hg,hgNe⟩ := Finset.not_subset.mp H2
      obtain ⟨hGb,hIg⟩ := Finset.mem_filter.mp hg
      refine Or.inr (selected_link_not_isolated_count ed a b ⟨e,he⟩ ⟨f,hf⟩ (Finset.not_disjoint_iff_nonempty_inter.mp hEF)
        (Or.inl ⟨⟨g,hGb⟩,?_,Finset.not_disjoint_iff_nonempty_inter.mp hIg⟩))
      simpa only [Finset.mem_singleton] using fun H : (⟨g,hGb⟩ : ↥b)=⟨f,hf⟩ =>
        hgNe (Finset.mem_singleton.mpr (congrArg Subtype.val H))
  · obtain ⟨g,hg,hgNe⟩ := Finset.not_subset.mp H1
    obtain ⟨hGa,hIg⟩ := Finset.mem_filter.mp hg
    refine Or.inr (selected_link_not_isolated_count ed a b ⟨e,he⟩ ⟨f,hf⟩ (Finset.not_disjoint_iff_nonempty_inter.mp hEF)
      (Or.inr ⟨⟨g,hGa⟩,?_,Finset.not_disjoint_iff_nonempty_inter.mp (by simpa only [disjoint_comm] using hIg)⟩))
    intro H
    exact hgNe (Finset.mem_singleton.mpr (congrArg Subtype.val H))

#print axioms selected_link_classification
end
end FKS
