import Suite.PrattV40QuantitativeShiftedSmoothComparison

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

theorem source_shift_smooth_event_domination {P S : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (hS : ∀ m∈S,2≤m) (s : ℝ)
    (n : ℕ) (b : Pratt.PrattFKLState P) (A : List ℕ→ℝ≥0∞)
    (hA : ∀ v : SmoothHistory P hP n b,
      (∀ m∈smoothHistoryWord hP n b v,m∈S) →
      shiftWordWeight s (smoothHistoryWord hP n b v)≤A (smoothHistoryWord hP n b v)*smoothHistoryWeight hP n b v) :
    (∑ u : ShiftHistory P S hP n b,
      if sourceWordSmooth P (shiftHistoryWord hP n b u)
      then shiftWordWeight s (shiftHistoryWord hP n b u) else 0) ≤
    ∑' v : SmoothHistory P hP n b,
      A (smoothHistoryWord hP n b v)*smoothHistoryWeight hP n b v := by
  classical
  let F := Finset.univ.filter (fun u : ShiftHistory P S hP n b =>
    sourceWordSmooth P (shiftHistoryWord hP n b u))
  have H (u : F) := source_shiftHistory_realized_smooth hP hS n b u.val (Finset.mem_filter.mp u.property).2
  let f (u : F) : SmoothHistory P hP n b := (H u).choose
  have HF (u : F) := (H u).choose_spec
  have hI : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply source_shiftTrace_injective hP n b
    exact Prod.ext ((HF u).1.symm.trans ((congrArg (smoothHistoryWord hP n b) h).trans (HF v).1))
      ((HF u).2.symm.trans ((congrArg (smoothHistoryStates hP n b) h).trans (HF v).2))
  rw [←Finset.sum_filter]
  calc
    _ = ∑ u : F,shiftWordWeight s (shiftHistoryWord hP n b u.val) := (Finset.sum_coe_sort _ _).symm
    _ ≤ ∑ u : F,A (smoothHistoryWord hP n b (f u))*smoothHistoryWeight hP n b (f u) := by
      apply Finset.sum_le_sum
      intro u _
      rw [←(HF u).1]
      apply hA
      rw [(HF u).1]
      exact shiftHistoryWord_mem hP n b u.val
    _ ≤ _ := by
      let g (v : SmoothHistory P hP n b) :=
        A (smoothHistoryWord hP n b v)*smoothHistoryWeight hP n b v
      calc
        (∑ u : F,g (f u)) = ∑ v∈Finset.univ.image f,g v :=
          (Finset.sum_image (fun a _ b _ h=>hI h)).symm
        _ ≤ ∑' v,g v := ENNReal.sum_le_tsum _


#print axioms source_shift_smooth_event_domination
end
end QuantitativePratt
