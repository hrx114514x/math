import Suite.PrattV40QuantitativeActualSingleFourierLaw
import Suite.PrattV40QuantitativeActualOffsetBridge
import Suite.PrattV40QuantitativeMultiRecordProfile

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 600000 in
/-- Exact single-frequency energy at the literal shortened multiscale clock. -/
theorem actual_multi_single_time_fourier (eta eps : ℝ) (heta : eta < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ P (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) m k b
      (G : Finset (SmoothHistory P hP (m+k) b)) (F : Finset SingleFrequencyIndex)
      (nk s : ℕ), 0 < nk → Real.log nk ≤ (5/4)*Real.log n →
      (∀ t ∈ G, SourceMultiContinuationBudget hP (m+k) b n eta s t) →
      s ≤ k →
      (∀ i ∈ F, i.Good (2*nk)) →
      (∑ i ∈ F, ‖∑ t ∈ G, ((smoothHistoryWeight hP (m+k) b t).toReal:ℂ) *
        circlePhase i.angle^(actualOffsetAt hP m k b t k)‖^2)
        ≤ 2*Real.exp (4*eps*Real.log n) := by
  have hr := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),
    hr.eventually (actual_multi_two_time_record_profile eta eps heta)] with n hn hProf
  intro P hP h2 m k b G F nk s hnk hlog hG hk hF
  let R := Real.exp (2*eps*Real.log n)
  let r := actualTwoTimeRecord hP m k b k
  let U := G.image (fun t => (r t).1)
  obtain ⟨hU,hv⟩ := hProf P hP h2 m k b G k le_rfl nk s (by exact_mod_cast hnk) hlog hG hk
  have hV (v : ℕ × ℕ) (hv : v ∈ U) : v.2 = 1 := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hv
    let w := (smoothHistoryWord hP (m+k) b t).take k
    have hw : w.length = k := by
      simp [w,List.length_take,smoothHistoryWord_length,min_eq_left (show k≤m+k by omega)]
    change Pratt.wordMultiplier (w.drop k) = 1
    rw [← hw,List.drop_length]
    rfl
  have h1 : endpointMultiplicity P 1 = 1 := by
    unfold endpointMultiplicity
    apply Finset.prod_eq_one
    intro p _
    rw [if_neg (hP p.val p.property).not_dvd_one]
  have H := actual_history_single_time_fourier hP h2 m k b G F (2*nk) (by omega)
    hF R (Real.exp_nonneg _) (by
      intro v hv'
      obtain ⟨ha,hb,hc,_⟩ := hv v hv'
      exact ⟨ha,by exact_mod_cast hc⟩) (by
        intro v hv'
        have H := (hv v hv').2.2.2
        rw [hV v hv',h1,Nat.cast_one,mul_one] at H
        exact H)
  have hMul : 2*R*(U.card:ℝ) ≤ 2*Real.exp (4*eps*Real.log n) := by
    have he : Real.exp (4*eps*Real.log n) = R*R := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hU (by positivity)
  refine le_trans ?_ (H.trans hMul)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  congr 2
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨h1',_⟩ := actualTwoTimeRecord_offsets_eq hP m k b t k le_rfl
  rw [← h1']

#print axioms actual_multi_single_time_fourier
end
end QuantitativePratt
