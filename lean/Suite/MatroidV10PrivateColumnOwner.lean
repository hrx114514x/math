import Suite.MatroidV10PrivateDerivativeRows
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {V G : Type} [DecidableEq V] [DecidableEq G]

/-- A nonzero two-variable derivative column has a nonzero entry in
every active owner group it touches. Cancellation can only happen when
both variables share one group, in which case the whole column is zero. -/
theorem private_two_variable_column_owner_support
    (S : Finset V) (hS : S.card≤2) (owner : V → G)
    (active : Finset G) (b : V → ℝ) (hb : ∀ v∈S,b v≠0)
    (hnon : ∃ g∈active,(∑ v ∈ S.filter (fun v => owner v=g),b v)≠0) :
    ∀ g∈active, (∑ v ∈ S.filter (fun v => owner v=g),b v)≠0 ↔
      ∃ v∈S,owner v=g := by
  classical
  intro g hg
  let T := S.filter (fun v => owner v=g)
  change (∑ v ∈ T,b v)≠0 ↔ _
  constructor
  · intro h
    have ht : T.Nonempty := by
      apply Classical.byContradiction
      intro hn
      exact h (by simp [Finset.not_nonempty_iff_eq_empty.mp hn])
    obtain ⟨v,hv⟩ := ht
    exact ⟨v,(Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2⟩
  · rintro ⟨v,hv,hvg⟩
    have hvT : v∈T := Finset.mem_filter.mpr ⟨hv,hvg⟩
    have hT_card : 0<T.card := Finset.card_pos.mpr ⟨v,hvT⟩
    have hSub : T⊆S := Finset.filter_subset _ _
    by_cases hOne : T.card=1
    · obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hOne
      have huS : u∈S := hSub (by simp [hu])
      simpa [hu] using hb u huS
    · have hEq : T=S := Finset.eq_of_subset_of_card_le hSub (by
        have hLe := Finset.card_le_card hSub
        omega)
      obtain ⟨j,hj,hjNZ⟩ := hnon
      have hjg : j=g := by
        apply Classical.byContradiction
        intro hn
        apply hjNZ
        apply Finset.sum_eq_zero
        intro a ha
        obtain ⟨haS,haJ⟩ := Finset.mem_filter.mp ha
        have haT : a∈T := hEq.symm ▸ haS
        have haG := (Finset.mem_filter.mp haT).2
        exact False.elim (hn (haJ.symm.trans haG))
      subst j
      exact hjNZ

#print axioms private_two_variable_column_owner_support
end
end MatroidBounds
