import Suite.PrattResumeLabelActualFirstPattern

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Total selector for whether the true cofactor occupies at least k source
bands. Exact away from band squares, bounded by the indicator everywhere. -/
theorem pratt_label_actual_marked_selector (C κ U : ℝ) (hC : 2≤C) (hU : 0<U)
    (S : Finset ℕ) (k m : ℕ) :
    let M := ∑ T∈S.powersetCard k,∑ a∈(prattLabelBandProducts C κ U T).filter (fun a=>a∣m),
      prattLabelPatternWeight C κ U S T (m/a)
    let I : ℝ := if k≤(prattLabelOccupied C κ U S m).card then 1 else 0
    M≤I ∧ ((∀ i∈S,∀ r∈prattLabelBand C κ U i,¬r^2∣m)  →  M=I) := by
  classical
  dsimp only
  let O := prattLabelOccupied C κ U S m
  have hI :
      (∑ T∈S.powersetCard k,if prattLabelFirstPattern O T k then (1:ℝ) else 0)=
      (if k≤O.card then 1 else 0) := by
    by_cases H : k≤O.card
    · rw [if_pos H]
      obtain ⟨T,hT,hUq⟩:=(pratt_label_first_pattern_exists_iff O k).mpr H
      have hTS : T⊆S := by
        intro i hi
        have H := hT.1 hi
        change i∈S.filter _ at H
        exact (Finset.mem_filter.mp H).1
      have hTM := Finset.mem_powersetCard.mpr ⟨hTS,hT.2.1⟩
      rw [Finset.sum_eq_single_of_mem T hTM]
      · rw [if_pos hT]
      · intro R hR hne
        rw [if_neg (fun h=>hne (hUq R h))]
    · rw [if_neg H]
      apply Finset.sum_eq_zero
      intro T hT
      rw [if_neg]
      intro HT
      apply H
      rw [←HT.2.1]
      exact Finset.card_le_card HT.1
  change _≤(if k≤O.card then 1 else 0) ∧
    ((∀ i∈S,∀ r∈prattLabelBand C κ U i,¬r^2∣m)  →  _=(if k≤O.card then 1 else 0))
  rw [←hI]
  constructor
  · exact Finset.sum_le_sum (fun T hT=>(pratt_label_actual_first_pattern_weight C κ U hC hU S T k m hT).1)
  · intro hSq
    apply Finset.sum_congr rfl
    intro T hT
    exact (pratt_label_actual_first_pattern_weight C κ U hC hU S T k m hT).2
      (fun i hi=>hSq i ((Finset.mem_powersetCard.mp hT).1 hi))

#print axioms pratt_label_actual_marked_selector
end
end Pratt
