import Suite.PrattV40QuantitativeElementaryGridThreeBranches

namespace QuantitativePratt
open Classical
noncomputable section

/-- Every genuinely nonexceptional vector has an actual retained set;
both marks and all internal exceptional edges are removed. -/
theorem source_nonbad_grid_keep (T : Finset ℕ)
    (U V : ∀ p : T,Finset (Fin p.val)) (I : Finset (T×T))
    (M : ∀ e : T×T,Finset (Fin e.1.val × Fin e.2.val)) (x : TargetDigitGrid T)
    (hGood : ¬(sourceGridSingleBad T ((T.card+7)/8) U x ∨
      sourceGridSingleBad T ((T.card+7)/8) V x ∨ sourceGridMatchingBad T ((T.card+7)/8) I M x)) :
    ∃ S : Finset T, T.card ≤ 2*S.card ∧
      (∀ p ∈ S, x p ∉ U p ∧ x p ∉ V p) ∧
      (∀ e ∈ I, (x e.1,x e.2) ∈ M e → e.1 ∉ S ∨ e.2 ∉ S) := by
  let A := (Finset.univ : Finset T).filter (fun p => x p ∈ U p)
  let B := (Finset.univ : Finset T).filter (fun p => x p ∈ V p)
  let E := I.filter (fun e => (x e.1,x e.2) ∈ M e)
  let k := (T.card+7)/8
  have hA : A.card < k := lt_of_not_ge (fun h => hGood (Or.inl h))
  have hB : B.card < k := lt_of_not_ge (fun h => hGood (Or.inr (Or.inl h)))
  have hE : ∀ e ⊆ E, IsResidueMatching e → e.card < k := by
    intro e he hm
    by_contra! h
    obtain ⟨e',he',hcard⟩ := Finset.exists_subset_card_eq h
    have hIE : e' ⊆ I := he'.trans (he.trans (Finset.filter_subset _ _))
    have hM : IsResidueMatching e' := fun a ha b hb hne => hm a (he' ha) b (he' hb) hne
    have hX (p : e') : (x p.val.1,x p.val.2) ∈ M p.val :=
      (Finset.mem_filter.mp (he (he' p.property))).2
    exact hGood (Or.inr (Or.inr ⟨e',⟨hIE,hcard,hM⟩,hX⟩))
  have hCard : (Finset.univ : Finset T).card = T.card := by simp
  have hA' : A.card < ((Finset.univ : Finset T).card+7)/8 := by rwa [hCard]
  have hB' : B.card < ((Finset.univ : Finset T).card+7)/8 := by rwa [hCard]
  have hE' : ∀ e ⊆ E, IsResidueMatching e → e.card < ((Finset.univ : Finset T).card+7)/8 := by
    rw [hCard]
    exact hE
  obtain ⟨S,_,hS,hMarks,hMatch⟩ :=
    keep_half_unmarked_no_edges (Finset.univ : Finset T) A B E hA' hB' hE'
  refine ⟨S,by rwa [hCard] at hS,?_,?_⟩
  · intro p hp
    exact ⟨fun h => (hMarks p hp).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),
      fun h => (hMarks p hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  · intro e he h
    exact hMatch e (Finset.mem_filter.mpr ⟨he,h⟩)

#print axioms source_nonbad_grid_keep
end
end QuantitativePratt
