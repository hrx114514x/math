import Suite.PrattV40QuantitativeActualSamePrimeObservation
import Suite.PrattV40QuantitativeActualOffsetBridge
import Suite.PrattV40QuantitativeMultiRecordProfile

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 700000 in
/-- Multiscale same-prime, distinct-time estimate for the actual finite
continuation. Pair membership and the power n^4ε follow from actual
literal budgets, not an assumed event-mass bound. -/
theorem actual_multi_same_prime_two_times (eta eps : ℝ) (heta : eta < eps) :
    ∀ᶠ n : ℝ in atTop, ∀ P (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) m k b
      (G : Finset (SmoothHistory P hP (m+k) b)) (j : ℕ) (hjk : j < k) (p x : ℕ),
      ∀ (nk : ℝ) (s : ℕ), 1 ≤ nk → Real.log nk ≤ (5/4)*Real.log n →
      (∀ t ∈ G, SourceMultiContinuationBudget hP (m+k) b n eta s t) →
      s ≤ j →
      p.Prime → p ∉ P → n ≤ (p:ℝ) → (p:ℝ) ≤ 2*nk →
      (∑ t ∈ G.filter (fun t => actualOffsetAt hP m k b t j ≡ x [MOD p] ∧
        actualOffsetAt hP m k b t k ≡ x [MOD p]), (smoothHistoryWeight hP (m+k) b t).toReal) ≤
        2*Real.exp ((-2+4*eps)*Real.log n) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),actual_multi_two_time_record_profile eta eps heta]
    with n hn hProf
  intro P hP h2 m k b G j hjk p x nk s hnk hlog hG hs hp hnot hpn hpb
  let R := Real.exp (2*eps*Real.log n)
  let f := actualTwoTimeRecord hP m k b j
  let U := G.image (fun t => (f t).1)
  obtain ⟨hU,hprofile⟩ := hProf P hP h2 m k b G j hjk.le nk s (by linarith) hlog hG hs
  have H := actual_same_prime_two_time_bound hP h2 m k b G j p x hjk.le hp R
    (Real.exp_nonneg _) (by
      intro v hv hd
      have hpos := (hprofile v hv).1
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
      let w := (smoothHistoryWord hP (m+k) b t).take k
      have hsubset : ∀ a ∈ w.take j, a.primeFactors ⊆ P := by
        intro a ha q hq
        obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
        exact smoothHistoryWord_prime_support hP (m+k) b t a
          ((List.take_sublist _ _).subset ((List.take_sublist _ _).subset ha)) q hprime hdiv
      exact hnot (prime_support_wordMultiplier hsubset (Nat.mem_primeFactors.mpr
        ⟨hp,hd,hpos.ne'⟩))) (by
      intro v hv
      obtain ⟨h1,h2',h3,_⟩ := hprofile v hv
      refine ⟨?_,h2'⟩
      have hl : 2*nk ≤ 2*(2*nk)^6 := by
        have he : 2*nk ≤ (2*nk)^6 := by
          conv_lhs => rw [← pow_one (2*nk)]
          exact pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 2*nk) (by decide)
        linarith
      exact_mod_cast hpb.trans (hl.trans h3)) (fun v hv => (hprofile v hv).2.2.2)
  have hEq : (∑ t ∈ G.filter (fun t => actualOffsetAt hP m k b t j ≡ x [MOD p] ∧
        actualOffsetAt hP m k b t k ≡ x [MOD p]), (smoothHistoryWeight hP (m+k) b t).toReal) =
      ∑ t ∈ G, (smoothHistoryWeight hP (m+k) b t).toReal *
      (if 0 < (f t).2.2 ∧ (f t).2.1 ≡ x [MOD p] ∧
        (f t).2.1 + (f t).1.1*(f t).2.2 ≡ x [MOD p] then (1:ℝ) else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨h1,h2'⟩ := actualTwoTimeRecord_offsets_eq hP m k b t j hjk.le
    have hp' := actualTwoTimeRecord_second_offset_pos hP m k b t j hjk
    change (f t).2.1 = _ at h1
    change (f t).2.1 + (f t).1.1*(f t).2.2 = _ at h2'
    change 0 < (f t).2.2 at hp'
    rw [h2', h1]
    simp only [hp',true_and]
    split <;> simp
  rw [hEq]
  refine H.trans ?_
  have hn' : 0 < n := by linarith
  have hnum : 2*R*(U.card:ℝ) ≤ 2*R*R :=
    mul_le_mul_of_nonneg_left hU (by positivity)
  have hden : n^2 ≤ (p:ℝ)^2 := pow_le_pow_left₀ hn'.le hpn _
  calc
    _ ≤ 2*R*R/n^2 := (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = _ := by
      have he : Real.exp ((-2+4*eps)*Real.log n) = R*R/(n^2) := by
        rw [show (-2+4*eps)*Real.log n = 2*eps*Real.log n + 2*eps*Real.log n -
          (2:ℕ)*Real.log n by push_cast; ring,Real.exp_sub,Real.exp_add,Real.exp_nat_mul,
          Real.exp_log hn']
      rw [he]
      ring

#print axioms actual_multi_same_prime_two_times
end
end QuantitativePratt
