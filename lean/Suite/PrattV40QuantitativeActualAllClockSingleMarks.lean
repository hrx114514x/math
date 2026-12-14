import Suite.PrattV40QuantitativeActualMultiSingleMarks
import Suite.PrattV40QuantitativeDigitMomentMarks
import Suite.PrattV40QuantitativeMarkTimeUnion

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

theorem actual_multi_single_marked_all_clock_times (eta : ℝ) (heta : eta < 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (h2 : 2 ∈ P)
      (h : ℕ) (b : Pratt.PrattFKLState P)
      (G : Finset (SmoothHistory P hP h b)) (T : Finset ℕ) (nk s J : ℕ)
      (hT : ∀ p ∈ T,p.Prime ∧ p ≤ 2*nk), 0 < nk → Real.log nk ≤ (5/4)*Real.log n →
      (∀ t ∈ G,SourceMultiContinuationBudget hP h b n eta s t) →
      s+J ≤ h → (J:ℝ) ≤ 2*Real.log n →
      (letI hz : ∀ p : T, NeZero p.val := fun p => ⟨(hT p.val p.property).1.ne_zero⟩
       let ρ := fun t : SmoothHistory P hP h b => (smoothHistoryWeight hP h b t).toReal
       let R (j : ℕ) (t : SmoothHistory P hP h b) :=
         Pratt.wordOffset ((smoothHistoryWord hP h b t).take (s+j+1))
       let M (p : T) (j : ℕ) := sourceSingleMarkDigits G p.val ρ (R j)
       ∑ p : T, (((Finset.range J).biUnion (M p)).card:ℝ)/p.val ≤
          Real.exp ((5/100)*Real.log n)) := by
  have hnR := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [actual_multi_single_marked_energy_total eta (1/100) heta,
    hnR.eventually source_mark_union_exponent] with n hOne hAs
  intro P hP h2 h b G T nk s J hT hnk hlog hG hfit hJ
  letI hz : ∀ p : T, NeZero p.val := fun p => ⟨(hT p.val p.property).1.ne_zero⟩
  let ρ := fun t : SmoothHistory P hP h b => (smoothHistoryWeight hP h b t).toReal
  let R (j : ℕ) (t : SmoothHistory P hP h b) :=
    Pratt.wordOffset ((smoothHistoryWord hP h b t).take (s+j+1))
  let M (p : T) (j : ℕ) := sourceSingleMarkDigits G p.val ρ (R j)
  have hMark (j : ℕ) (hj : j ∈ Finset.range J) :
      (∑ p : T,((M p j).card:ℝ)/p.val) ≤ 32*Real.exp ((4/100)*Real.log n) := by
    let k := s+j+1
    have hkh : k ≤ h := by have H := Finset.mem_range.mp hj; omega
    obtain ⟨m,hm⟩ : ∃ m,h=m+k := ⟨h-k,by omega⟩
    subst h
    have H := hOne P hP h2 m k b G T nk s hT hnk hlog hG (by dsimp [k]; omega)
    dsimp only [M]
    simp_rw [sourceSingleMarkDigits_card]
    have he : (4:ℝ)*(1/100) = 4/100 := by norm_num
    rw [he] at H
    exact H
  have hUnion := weighted_mark_time_union (Finset.univ : Finset T) (Finset.range J)
    (fun p => Fin p.val) M (fun p => (1:ℝ)/p.val) (fun _ _ => by positivity)
  have hDec (p : T) : @Finset.biUnion ℕ (Fin p.val) (Classical.decEq _) (Finset.range J) (M p) =
      (Finset.range J).biUnion (M p) := by
    ext x
    simp only [Finset.mem_biUnion]
  simp_rw [hDec] at hUnion
  have hA : (∑ p : T, (((Finset.range J).biUnion (M p)).card:ℝ)/p.val) ≤
      ∑ j ∈ Finset.range J, ∑ p : T, ((M p j).card:ℝ)/p.val := by
    simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using hUnion
  refine hA.trans ((Finset.sum_le_sum hMark).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hs := (hAs J hJ).1
  convert hs using 1 <;> ring

#print axioms actual_multi_single_marked_all_clock_times
end
end QuantitativePratt
