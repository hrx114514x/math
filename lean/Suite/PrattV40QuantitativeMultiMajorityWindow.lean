import Suite.PrattV40QuantitativeWindowCount

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

/-- The manuscript counts a prefix-window failure only when a
majority of its target groups fail. A double count saves the number
of groups: the complete bad-block rate is three times one window rate. -/
theorem multi_majority_window_failure_count {I X : Type*}
    (G : Finset I) (W : Finset X) (hG : G.Nonempty)
    (failed : I → X → Prop) (contFailed : X → Prop) (R : ℝ)
    (hGroup : ∀ i ∈ G, ((W.filter (failed i)).card:ℝ) ≤ R)
    (hCont : ((W.filter contFailed).card:ℝ) ≤ R) :
    ((W.filter (fun x => contFailed x ∨
      (G.card:ℝ)/2 ≤ ((G.filter (fun i => failed i x)).card:ℝ))).card:ℝ) ≤ 3*R := by
  let C := W.filter contFailed
  let B := W.filter (fun x => (G.card:ℝ)/2 ≤ ((G.filter (fun i => failed i x)).card:ℝ))
  have hG0 : 0 < (G.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hG
  have hB : (B.card:ℝ) ≤ 2*R := by
    have he : (B.card:ℝ) * ((G.card:ℝ)/2) ≤
        ∑ x ∈ B, ((G.filter (fun i => failed i x)).card:ℝ) := by
      rw [show (B.card:ℝ) * ((G.card:ℝ)/2) = ∑ _x ∈ B, ((G.card:ℝ)/2) by simp [nsmul_eq_mul]]
      exact Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    have he' : (∑ x ∈ B, ((G.filter (fun i => failed i x)).card:ℝ)) ≤
        (G.card:ℝ)*R := by
      calc
        _ = ∑ x ∈ B, ∑ i ∈ G, if failed i x then (1:ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← Finset.sum_filter]
          simp
        _ = ∑ i ∈ G, ∑ x ∈ B, if failed i x then (1:ℝ) else 0 := Finset.sum_comm
        _ = ∑ i ∈ G, ((B.filter (failed i)).card:ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter]
          simp
        _ ≤ ∑ _i ∈ G, R := by
          apply Finset.sum_le_sum
          intro i hi
          have hsub : B.filter (failed i) ⊆ W.filter (failed i) :=
            Finset.filter_subset_filter _ (Finset.filter_subset _ _)
          exact (by exact_mod_cast Finset.card_le_card hsub :
            ((B.filter (failed i)).card:ℝ) ≤ ((W.filter (failed i)).card:ℝ)).trans (hGroup i hi)
        _ = _ := by simp [nsmul_eq_mul]
    apply (le_of_mul_le_mul_right _ (by linarith : 0 < (G.card:ℝ)/2))
    exact (he.trans he').trans_eq (by ring)
  have hh : W.filter (fun x => contFailed x ∨
      (G.card:ℝ)/2 ≤ ((G.filter (fun i => failed i x)).card:ℝ)) = C ∪ B := by
    ext x
    simp [C,B,and_or_left]
  rw [hh]
  have h := Finset.card_union_le C B
  have h' : ((C ∪ B).card:ℝ) ≤ (C.card:ℝ)+(B.card:ℝ) := by exact_mod_cast h
  exact h'.trans (by linarith)

#print axioms multi_majority_window_failure_count
end
end QuantitativePratt

