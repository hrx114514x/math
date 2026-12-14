import Suite.PrattV40QuantitativeActualDistinctPrimeObservation
import Suite.PrattV40QuantitativeActualOffsetBridge
import Suite.PrattV40QuantitativeMultiRecordProfile

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 800000 in
/-- Literal §5 pointwise cross-prime estimate used to pay bad edges.
Equal times are allowed. No incoming mass or assumed residue law. -/
theorem actual_multi_cross_prime_pointwise (eta eps : ℝ) (heta : eta < eps) :
    ∀ᶠ n : ℝ in atTop, ∀ P (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) m k b
      (G : Finset (SmoothHistory P hP (m+k) b)) (j : ℕ) (hjk : j ≤ k) (p q x y : ℕ),
      ∀ (nk : ℝ) (s : ℕ), 1 ≤ nk → Real.log nk ≤ (5/4)*Real.log n →
      (∀ t ∈ G, SourceMultiContinuationBudget hP (m+k) b n eta s t) →
      s ≤ j →
      p.Prime → q.Prime → p ≠ q → (p:ℝ) ≤ 2*nk → (q:ℝ) ≤ 2*nk →
      (∑ t ∈ G.filter (fun t => actualOffsetAt hP m k b t j ≡ x [MOD p] ∧
        actualOffsetAt hP m k b t k ≡ y [MOD q]), (smoothHistoryWeight hP (m+k) b t).toReal) ≤
        2*Real.exp (4*eps*Real.log n)/((p:ℝ)*q) := by
  filter_upwards [actual_multi_two_time_record_profile eta eps heta] with n hProf
  intro P hP h2 m k b G j hjk p q x y nk s hnk hlog hG hs hp hq hpq hpb hqb
  let R := Real.exp (2*eps*Real.log n)
  let f := actualTwoTimeRecord hP m k b j
  let U := G.image (fun t => (f t).1)
  obtain ⟨hU,hprofile⟩ := hProf P hP h2 m k b G j hjk nk s (by linarith) hlog hG hs
  have H := actual_distinct_prime_two_time_bound hP h2 m k b G j p q x y hjk hp.pos hq.pos
    ((Nat.coprime_primes hp hq).mpr hpq) R (Real.exp_nonneg _) (by
      intro v hv
      obtain ⟨h1,h2',h3,_⟩ := hprofile v hv
      refine ⟨?_,h2'⟩
      have hl : (2*nk)^2 ≤ 2*(2*nk)^6 := by
        have hpow : (2*nk)^2 ≤ (2*nk)^6 :=
          pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 2*nk) (by decide)
        linarith [show 0 ≤ (2*nk)^6 by positivity]
      have hprod : (p:ℝ)*q ≤ (2*nk)^2 := by
        rw [pow_two]
        exact mul_le_mul hpb hqb (by positivity) (by positivity)
      exact_mod_cast hprod.trans (hl.trans h3)) (fun v hv => (hprofile v hv).2.2.2)
  have hEq : (∑ t ∈ G.filter (fun t => actualOffsetAt hP m k b t j ≡ x [MOD p] ∧
        actualOffsetAt hP m k b t k ≡ y [MOD q]), (smoothHistoryWeight hP (m+k) b t).toReal) =
      ∑ t ∈ G, (smoothHistoryWeight hP (m+k) b t).toReal *
      (if (f t).2.1 ≡ x [MOD p] ∧
        (f t).2.1 + (f t).1.1*(f t).2.2 ≡ y [MOD q] then (1:ℝ) else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨h1,h2'⟩ := actualTwoTimeRecord_offsets_eq hP m k b t j hjk
    change (f t).2.1 = _ at h1
    change (f t).2.1 + (f t).1.1*(f t).2.2 = _ at h2'
    rw [h2',h1]
    split <;> simp
  rw [hEq]
  refine H.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : Real.exp (4*eps*Real.log n) = R*R := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hU (by positivity)

#print axioms actual_multi_cross_prime_pointwise
end
end QuantitativePratt
