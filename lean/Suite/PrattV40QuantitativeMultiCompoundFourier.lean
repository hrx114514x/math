import Suite.PrattV40QuantitativeActualFourierLaw
import Suite.PrattV40QuantitativeActualOffsetBridge
import Suite.PrattV40QuantitativeMultiRecordProfile

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 600000 in
/-- Exact compound Fourier estimate across the original shortened windows, for the true
light law. No large-sieve or profile hypothesis remains. -/
theorem actual_multi_two_time_fourier (eta eps : ℝ) (heta : eta < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ P (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) m k b
      (G : Finset (SmoothHistory P hP (m+k) b)) (j : ℕ) (hj : j ≤ k)
      (F : Finset CompoundFrequencyIndex) (nk s : ℕ), 0 < nk →
      Real.log nk ≤ (5/4)*Real.log n →
      (∀ t ∈ G, SourceMultiContinuationBudget hP (m+k) b n eta s t) →
      s ≤ j →
      (∀ i ∈ F, i.Good (2*nk)) →
      (∑ i ∈ F, ‖∑ t ∈ G, ((smoothHistoryWeight hP (m+k) b t).toReal:ℂ) *
        circlePhase (((i.a:ℝ)/i.p)*(actualOffsetAt hP m k b t j) +
          ((i.b:ℝ)/i.q)*(actualOffsetAt hP m k b t k))‖^2)
        ≤ 4*Real.exp (4*eps*Real.log n) := by
  have hr := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),
    hr.eventually (actual_multi_two_time_record_profile eta eps heta)] with n hn hProf
  intro P hP h2 m k b G j hj F nk s hnk hlog hG hj' hF
  let R := Real.exp (2*eps*Real.log n)
  obtain ⟨hU,hv⟩ := hProf P hP h2 m k b G j hj nk s (by exact_mod_cast hnk) hlog hG hj'
  have H := actual_history_two_time_fourier hP h2 m k b G j hj F (2*nk) (by omega)
    hF R (Real.exp_nonneg _) (by
      intro v hv'
      obtain ⟨ha,hb,hc,_⟩ := hv v hv'
      exact ⟨ha,hb,by exact_mod_cast hc⟩) (fun v hv' => (hv v hv').2.2.2)
  have hMul : 4*R *
      ((G.image (fun t => (actualTwoTimeRecord hP m k b j t).1)).card:ℝ) ≤
      4*Real.exp (4*eps*Real.log n) := by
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
  obtain ⟨h1,h2'⟩ := actualTwoTimeRecord_offsets_eq hP m k b t j hj
  let r := actualTwoTimeRecord hP m k b j t
  change r.2.1 = _ at h1
  change r.2.1 + r.1.1*r.2.2 = _ at h2'
  have hc : ((r.2.1:ℝ)+r.1.1*r.2.2) = actualOffsetAt hP m k b t k := by
    exact_mod_cast h2'
  rw [← hc, ← h1]

#print axioms actual_multi_two_time_fourier
end
end QuantitativePratt
