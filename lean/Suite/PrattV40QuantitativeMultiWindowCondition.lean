import Suite.PrattV40QuantitativeActualFullBlock
import Suite.PrattV40QuantitativeHistoryPrefixImage

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

/-- Conditioning on the state just before a target window, inside one
actual long history. Initial and final windows may be discarded; no
other pivot values, and no independence of other overlapping windows,
are assumed. -/
theorem actual_window_event_uniform {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (a l d : ℕ) (b : Pratt.PrattFKLState P)
    (X : Finset (SmoothHistory P hP (d+(l+a)) b))
    (F : ∀ c : Pratt.PrattFKLState P, Finset (SmoothHistory P hP l c))
    (β : ℝ≥0∞)
    (hX : ∀ t ∈ X,
      let e := (splitSmoothHistory hP d (l+a) b t).1
      let q := splitSmoothHistory hP l a b e
      q.2 ∈ F (smoothHistoryEndpoint hP a b q.1))
    (hF : ∀ c, (∑ u ∈ F c, smoothHistoryWeight hP l c u) ≤ β) :
    (∑ t ∈ X, smoothHistoryWeight hP (d+(l+a)) b t) ≤ β := by
  let Y := X.image (fun t => (splitSmoothHistory hP d (l+a) b t).1)
  let V := Y.image (fun e => (splitSmoothHistory hP l a b e).1)
  let G (q : SmoothHistory P hP a b) := F (smoothHistoryEndpoint hP a b q)
  have hy (t) (ht : t ∈ Y) :
      let z := splitSmoothHistory hP l a b t; z.1 ∈ V ∧ z.2 ∈ G z.1 := by
    have hs : (splitSmoothHistory hP l a b t).1 ∈ V := Finset.mem_image_of_mem _ ht
    obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp ht
    exact ⟨hs,hX s hs'⟩
  apply (actual_history_prefix_image_mass hP d (l+a) b X).trans
  have HH := actual_pivot_full_block_bound hP l a b V G Y (fun _ => False) β 0 hy
    (by simp) (fun q _ _ => hF (smoothHistoryEndpoint hP a b q))
  simpa using HH

/-- Summing probabilities over windows only uses an ordinary union
bound, even when the windows overlap in every realized history. -/
theorem actual_overlapping_window_union_bound {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (k : ℕ) (b : Pratt.PrattFKLState P)
    {ι : Type*} (I : Finset ι)
    (X : ι → Finset (SmoothHistory P hP k b)) (β : ι → ℝ≥0∞)
    (h : ∀ i ∈ I, (∑ t ∈ X i, smoothHistoryWeight hP k b t) ≤ β i) :
    (∑ t ∈ I.biUnion X, smoothHistoryWeight hP k b t) ≤ ∑ i ∈ I, β i := by
  classical
  let w := smoothHistoryWeight hP k b
  let U := I.biUnion X
  have hn (i : ι) (hi : i ∈ I) : X i ⊆ U :=
    fun t ht => Finset.mem_biUnion.mpr ⟨i,hi,ht⟩
  have h0 (t) (ht : t ∈ U) : w t ≤ ∑ i ∈ I, if t ∈ X i then w t else 0 := by
    obtain ⟨i,hi,hxt⟩ := Finset.mem_biUnion.mp ht
    have hh := Finset.single_le_sum (f := fun i => if t ∈ X i then w t else 0)
      (fun _ _ => zero_le _) hi
    simpa [hxt] using hh
  calc
    _ ≤ ∑ t ∈ U, ∑ i ∈ I, if t ∈ X i then w t else 0 := Finset.sum_le_sum h0
    _ = ∑ i ∈ I, ∑ t ∈ U, if t ∈ X i then w t else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_filter]
      have he : U.filter (fun t => t ∈ X i) = X i := by
        ext t
        exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h =>
          Finset.mem_filter.mpr ⟨hn i hi h,h⟩⟩
      rw [he]
      exact h i hi

#print axioms actual_window_event_uniform
#print axioms actual_overlapping_window_union_bound
end
end QuantitativePratt
