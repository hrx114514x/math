import Suite.PrattV40QuantitativeArbitraryOrderedPairMarks
import Suite.PrattV40QuantitativePairDigitMarkSwap
import Suite.PrattV40QuantitativeMarkTimeUnion

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 500000 in
theorem actual_multi_pair_marked_all_clock_times (eta : ℝ) (heta : eta < 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (h2 : 2 ∈ P)
      (h : ℕ) (b : Pratt.PrattFKLState P)
      (G : Finset (SmoothHistory P hP h b)) (T : Finset ℕ) (nk s J : ℕ)
      (hT : ∀ p ∈ T,p.Prime ∧ p ≤ 2*nk), 0 < nk → Real.log nk ≤ (5/4)*Real.log n →
      (∀ t ∈ G,SourceMultiContinuationBudget hP h b n eta s t) →
      s+J ≤ h → (J:ℝ) ≤ 2*Real.log n →
      (let Q := orderedDistinctPrimeGrid T
       letI hz₁ : ∀ e : Q, NeZero e.val.1 := fun e => ⟨(hT _ (mem_orderedDistinctPrimeGrid_fst e.property)).1.ne_zero⟩
       letI hz₂ : ∀ e : Q, NeZero e.val.2 := fun e => ⟨(hT _ (mem_orderedDistinctPrimeGrid_snd e.property)).1.ne_zero⟩
       let ρ := fun t : SmoothHistory P hP h b => (smoothHistoryWeight hP h b t).toReal
       let R (j : ℕ) (t : SmoothHistory P hP h b) :=
         Pratt.wordOffset ((smoothHistoryWord hP h b t).take (s+j+1))
       let M (e : Q) (j : ℕ×ℕ) := sourcePairMarkDigits G e.val.1 e.val.2 ρ (R j.1) (R j.2)
       ∑ e : Q, ((((Finset.range J).product (Finset.range J)).biUnion (M e)).card:ℝ) /
         ((e.val.1:ℝ)*e.val.2) ≤ Real.exp ((5/100)*Real.log n)) := by
  have hnR := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [actual_multi_ordered_pair_marks_in_full_word eta (1/100) heta,
    hnR.eventually source_mark_union_exponent] with n hOne hAs
  intro P hP h2 h b G T nk s J hT hnk hlog hG hfit hJ
  let Q := orderedDistinctPrimeGrid T
  letI hz₁ : ∀ e : Q, NeZero e.val.1 := fun e => ⟨(hT _ (mem_orderedDistinctPrimeGrid_fst e.property)).1.ne_zero⟩
  letI hz₂ : ∀ e : Q, NeZero e.val.2 := fun e => ⟨(hT _ (mem_orderedDistinctPrimeGrid_snd e.property)).1.ne_zero⟩
  let ρ := fun t : SmoothHistory P hP h b => (smoothHistoryWeight hP h b t).toReal
  let R (j : ℕ) (t : SmoothHistory P hP h b) :=
    Pratt.wordOffset ((smoothHistoryWord hP h b t).take (s+j+1))
  let M (e : Q) (j : ℕ×ℕ) := sourcePairMarkDigits G e.val.1 e.val.2 ρ (R j.1) (R j.2)
  let A := (Finset.range J).product (Finset.range J)
  let E (j : ℕ×ℕ) (e : Q) := ((M e j).card:ℝ)/((e.val.1:ℝ)*e.val.2)
  have hDirect (j : ℕ×ℕ) (hl : j.2 < J) (hj : j.1 ≤ j.2) :
      (∑ e : Q,E j e) ≤ 4*Real.exp ((4/100)*Real.log n) := by
    have H := hOne P hP h2 h b G T nk s (s+j.1+1) (s+j.2+1)
      hT hnk hlog hG (by omega) (by omega) (by omega)
    have he : (4:ℝ)*(1/100) = 4/100 := by norm_num
    rw [he,mul_comm (Real.exp ((4/100)*Real.log n)) (4:ℝ)] at H
    exact H
  have hMark (j : ℕ×ℕ) (hj : j ∈ A) :
      (∑ e : Q,E j e) ≤ 4*Real.exp ((4/100)*Real.log n) := by
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hj
    have hu' := Finset.mem_range.mp hu
    have hv' := Finset.mem_range.mp hv
    by_cases hm : j.1 ≤ j.2
    · exact hDirect j hv' hm
    · let swap : Q ≃ Q := sourcePrimePairSwapEquiv T
      have he (e : Q) : E j e = E j.swap (swap e) := by
        change ((sourcePairMarkDigits G e.val.1 e.val.2 ρ (R j.1) (R j.2)).card:ℝ) /
          ((e.val.1:ℝ)*e.val.2) =
          ((sourcePairMarkDigits G e.val.2 e.val.1 ρ (R j.2) (R j.1)).card:ℝ) /
          ((e.val.2:ℝ)*e.val.1)
        rw [source_pair_mark_digits_swap_card, mul_comm (e.val.1:ℝ)]
      have H : (∑ e : Q,E j e) = ∑ e : Q,E j.swap e := by
        simp_rw [he]
        exact Equiv.sum_comp swap (E j.swap)
      rw [H]
      exact hDirect j.swap hu' (by simpa using (Nat.le_of_lt (Nat.lt_of_not_ge hm)))
  have hUnion := weighted_mark_time_union (Finset.univ : Finset Q) A
    (fun e => Fin e.val.1 × Fin e.val.2) M (fun e => (1:ℝ)/((e.val.1:ℝ)*e.val.2))
    (fun _ _ => by positivity)
  have hDec (e : Q) : @Finset.biUnion (ℕ×ℕ) (Fin e.val.1 × Fin e.val.2) (Classical.decEq _) A (M e) =
      A.biUnion (M e) := by
    ext x
    simp only [Finset.mem_biUnion]
  simp_rw [hDec] at hUnion
  have hA : (∑ e : Q, ((A.biUnion (M e)).card:ℝ)/((e.val.1:ℝ)*e.val.2)) ≤
      ∑ j ∈ A,∑ e : Q,E j e := by
    simpa only [E,div_eq_mul_inv,one_mul,mul_one,mul_comm] using hUnion
  refine hA.trans ((Finset.sum_le_sum hMark).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  have hCard : A.card = J*J := by simp [A]
  rw [hCard,Nat.cast_mul]
  have H := (hAs J hJ).2
  convert H using 1 <;> ring

#print axioms actual_multi_pair_marked_all_clock_times
end
end QuantitativePratt
