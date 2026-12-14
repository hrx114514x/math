import Suite.PrattV40QuantitativeActualMultiPairMarks
import Suite.PrattV40QuantitativeDigitMomentMarks

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

/-- A literal pair of clock tests on the full continuation. The two
observations can be earlier than the actual continuation endpoint. -/
theorem actual_multi_ordered_pair_marks_in_full_word (eta eps : ℝ) (heta : eta < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (h2 : 2 ∈ P)
      (h : ℕ) (b : Pratt.PrattFKLState P)
      (G : Finset (SmoothHistory P hP h b)) (T : Finset ℕ) (nk s j l : ℕ)
      (hT : ∀ p ∈ T,p.Prime ∧ p ≤ 2*nk), 0 < nk → Real.log nk ≤ (5/4)*Real.log n →
      (∀ t ∈ G,SourceMultiContinuationBudget hP h b n eta s t) →
      s ≤ j → j ≤ l → l ≤ h →
      (let Q := orderedDistinctPrimeGrid T
       letI hz₁ : ∀ e : Q, NeZero e.val.1 := fun e => ⟨(hT _ (mem_orderedDistinctPrimeGrid_fst e.property)).1.ne_zero⟩
       letI hz₂ : ∀ e : Q, NeZero e.val.2 := fun e => ⟨(hT _ (mem_orderedDistinctPrimeGrid_snd e.property)).1.ne_zero⟩
       let ρ := fun t : SmoothHistory P hP h b => (smoothHistoryWeight hP h b t).toReal
       let C (j : ℕ) (t : SmoothHistory P hP h b) := Pratt.wordOffset ((smoothHistoryWord hP h b t).take j)
       ∑ e : Q, ((sourcePairMarkDigits G e.val.1 e.val.2 ρ (C j) (C l)).card:ℝ) /
           ((e.val.1:ℝ)*e.val.2) ≤ Real.exp (4*eps*Real.log n)*4) := by
  filter_upwards [actual_multi_pair_marked_energy_total eta eps heta] with n hRaw
  intro P hP h2 h b G T nk s j l hT hnk hlog hG hs hj hl
  obtain ⟨m,hm⟩ : ∃ m,h=m+l := ⟨h-l,by omega⟩
  subst h
  have H := hRaw P hP h2 m l b G T nk s j hT hnk hlog hG hs hj
  simp_rw [sourcePairMarkDigits_card]
  simpa only [sourcePairMarkZMod,actualOffsetAt,mul_comm] using H

#print axioms actual_multi_ordered_pair_marks_in_full_word
end
end QuantitativePratt
