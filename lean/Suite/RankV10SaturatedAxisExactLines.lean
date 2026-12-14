import Suite.RankV10OriginalThreeD
import Suite.RankInterpolation
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000


/-- In the commuting-axis equality scenario, weight saturation turns
containment of an axis's nodes in a projective line into exact
incidence. Distinct axes must give distinct lines by the exterior
pair-uniqueness and the two-label lower bound. -/
theorem saturated_commuting_axes_have_distinct_exact_lines
    {E I L : Type*} [Fintype I]
    (occ : E → I → Prop) (on : L → I → Prop) [DecidableRel occ] [DecidableRel on]
    (w : I → ℕ) (n : ℕ)
    (pos : ∀ i, 0<w i) (small : ∀ i, w i<n)
    (hn : 0<n)
    (mass : ∀ e, ∑ i : I, (if occ e i then w i else 0)=n)
    (lineMass : ∀ l, ∑ i : I, (if on l i then w i else 0)≤n)
    (axisOn : ∀ e, ∃ l, ∀ i, occ e i → on l i)
    (pairUnique : ∀ e f, e≠f → ∀ i j, occ e i → occ f i → occ e j → occ f j → i=j) :
    ∃ Line : E ↪ L, (∀ e i, on (Line e) i ↔ occ e i) ∧
      (∀ e, ∃ i j, i≠j ∧ occ e i ∧ occ e j) := by
  classical
  choose ll hll using axisOn
  have exactOn (e : E) (i : I) : on (ll e) i ↔ occ e i := by
    refine ⟨fun h => ?_,hll e i⟩
    by_contra hh
    have hpoint (j : I) (_ : j ∈ (Finset.univ : Finset I)) :
        (if occ e j then w j else 0)≤ if on (ll e) j then w j else 0 := by
      by_cases h1 : occ e j
      · simp [h1,hll e j h1]
      · simp [h1]
    have H := Finset.sum_lt_sum hpoint
      (⟨i,Finset.mem_univ i,by simp [h,hh,pos i]⟩ :
        ∃ j ∈ (Finset.univ : Finset I), (if occ e j then w j else 0)<
          (if on (ll e) j then w j else 0))
    have hBound := lineMass (ll e)
    rw [mass e] at H
    omega
  have two (e : E) : ∃ i j, i≠j ∧ occ e i ∧ occ e j := by
    have one : ∃ i, occ e i := by
      by_contra! H
      have hh := mass e
      simp [H] at hh
      omega
    obtain ⟨i,hi⟩ := one
    by_contra H
    have hNo (j : I) (hj : j≠i) : ¬occ e j := by
      intro hj'
      exact H ⟨i,j,Ne.symm hj,hi,hj'⟩
    have hsum := mass e
    rw [Finset.sum_eq_single i] at hsum
    · rw [if_pos hi] at hsum
      exact (Nat.ne_of_lt (small i)) hsum
    · intro j _ hj; simp [hNo j hj]
    · simp
  have inj : Function.Injective ll := by
    intro e f hl
    by_contra hne
    obtain ⟨i,j,hij,hi,hj⟩ := two e
    have hfi : occ f i := (exactOn f i).mp (hl ▸ (exactOn e i).mpr hi)
    have hfj : occ f j := (exactOn f j).mp (hl ▸ (exactOn e j).mpr hj)
    exact hij (pairUnique e f hne i j hi hfi hj hfj)
  exact ⟨⟨ll,inj⟩,exactOn,two⟩

#print axioms saturated_commuting_axes_have_distinct_exact_lines

end PPTRank
