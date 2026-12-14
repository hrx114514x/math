import Suite.MatroidV10RigidityRowDeficit

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E V K A : Type} [Fintype E] [Fintype V] [Fintype K] [Fintype A] [DecidableEq E]

/-- Disjoint nonempty collections of rows with identical sums within each
    owner force a row dimension loss of at least |K|−|A|. -/
theorem disjoint_group_row_dimension (row : V → Finset E)
    (rows : K → Finset V) (owner : K → A)
    (hNon : ∀ i, (rows i).Nonempty)
    (hDis : ∀ i j, i ≠ j → Disjoint (rows i) (rows j))
    (hSum : ∀ i j, owner i=owner j → ∀ x : E → ℝ,
      (∑ v ∈ rows i, rankLoad x (row v)) = ∑ v ∈ rows j, rankLoad x (row v))
    (hInj : Function.Injective (traceLinear row)) :
    Fintype.card E + Fintype.card K ≤ Fintype.card V + Fintype.card A := by
  classical
  let ref (i : K) : K := (show ∃ j, owner j = owner i from ⟨i,rfl⟩).choose
  have href (i : K) : owner (ref i) = owner i :=
    (show ∃ j, owner j = owner i from ⟨i,rfl⟩).choose_spec
  have hrefEq {i j : K} (h : owner i=owner j) : ref i=ref j := by
    simp only [ref,h]
  have hrefFix (i : K) : ref (ref i)=ref i := hrefEq (href i)
  let chosen (i : K) : V := (hNon i).choose
  have hchosen (i : K) : chosen i ∈ rows i := (hNon i).choose_spec
  have hChosenInj : Function.Injective chosen := by
    intro i j h
    by_contra hn
    exact Finset.disjoint_left.mp (hDis i j hn) (hchosen i) (h.symm ▸ hchosen j)
  let del : Finset K := Finset.univ.filter (fun i => ref i ≠ i)
  let fixed : Finset K := Finset.univ.filter (fun i => ref i = i)
  let gone := del.image chosen
  let kept := (Finset.univ : Finset V) \ gone
  have hFixed : fixed.card ≤ Fintype.card A := by
    have hinj : Set.InjOn owner (↑fixed : Set K) := by
      intro i hi j hj h
      have hi' : ref i=i := (Finset.mem_filter.mp hi).2
      have hj' : ref j=j := (Finset.mem_filter.mp hj).2
      exact hi'.symm.trans ((hrefEq h).trans hj')
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  have hAll : del.card+fixed.card=Fintype.card K := by
    have hD : Disjoint del fixed := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hu : del ∪ fixed = Finset.univ := by
      ext i
      by_cases h : ref i=i <;> simp [del,fixed,h]
    rw [← Finset.card_union_of_disjoint hD, hu,Finset.card_univ]
  have hGone : gone.card=del.card := Finset.card_image_of_injective _ hChosenInj
  have hKept : kept.card=Fintype.card V-gone.card := by
    simp [kept,Finset.card_sdiff (Finset.subset_univ gone)]
  have hSafe : Function.Injective (traceLinear (fun v : {v : V // v ∈ kept} => row v.val)) := by
    intro x y hxy
    have hEq (v : V) (hv : v∉gone) : rankLoad x (row v)=rankLoad y (row v) :=
      congrFun hxy ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩⟩
    apply hInj
    funext v
    change rankLoad x (row v)=rankLoad y (row v)
    by_cases hv : v∈gone
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      have hRef : (∑ u ∈ rows (ref i),rankLoad x (row u)) =
          ∑ u ∈ rows (ref i),rankLoad y (row u) := by
        apply Finset.sum_congr rfl
        intro u hu
        apply hEq
        intro hg
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
        have hji : j = ref i := by
          by_cases hne : j = ref i
          · exact hne
          · exact False.elim (Finset.disjoint_left.mp (hDis j (ref i) hne) (hchosen j) hu)
        subst j
        exact (Finset.mem_filter.mp hj).2 (hrefFix i)
      have hRest : (∑ u ∈ (rows i).erase (chosen i),rankLoad x (row u)) =
          ∑ u ∈ (rows i).erase (chosen i),rankLoad y (row u) := by
        apply Finset.sum_congr rfl
        intro u hu
        apply hEq
        intro hu'
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu'
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hu
        have hji : j=i := by
          by_cases hn : j=i
          · exact hn
          · exact False.elim (Finset.disjoint_left.mp (hDis j i hn) (hchosen j) hm)
        subst j
        exact hne rfl
      have hx := Finset.sum_erase_add (rows i) (fun u => rankLoad x (row u)) (hchosen i)
      have hy := Finset.sum_erase_add (rows i) (fun u => rankLoad y (row u)) (hchosen i)
      rw [hSum i (ref i) (href i).symm x] at hx
      rw [hSum i (ref i) (href i).symm y] at hy
      linarith only [hx,hy,hRest,hRef]
    · exact hEq v hv
  have hCount : Fintype.card E ≤ kept.card := by
    simpa using LinearMap.finrank_le_finrank_of_injective hSafe
  have hBound := Finset.card_le_univ gone
  omega

#print axioms disjoint_group_row_dimension
end
end MatroidBounds
