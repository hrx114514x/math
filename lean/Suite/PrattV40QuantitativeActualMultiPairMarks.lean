import Suite.PrattV40QuantitativeMultiCompoundFourier
import Suite.PrattV40QuantitativeNatMarkedEnergy

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

theorem mem_orderedDistinctPrimeGrid_fst {T : Finset ℕ} {e : ℕ×ℕ}
    (he : e ∈ orderedDistinctPrimeGrid T) : e.1 ∈ T :=
  (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1

theorem mem_orderedDistinctPrimeGrid_snd {T : Finset ℕ} {e : ℕ×ℕ}
    (he : e ∈ orderedDistinctPrimeGrid T) : e.2 ∈ T :=
  (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2

set_option maxHeartbeats 500000 in
/-- The total literal marked-pair proportion at two prescribed times
comes from the verified actual continuation law, not from assumed marks. -/
theorem actual_multi_pair_marked_energy_total (eta eps : ℝ) (heta : eta < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (h2 : 2 ∈ P)
      (m k : ℕ) (b : Pratt.PrattFKLState P)
      (G : Finset (SmoothHistory P hP (m+k) b)) (T : Finset ℕ) (nk s j : ℕ)
      (hT : ∀ p ∈ T, p.Prime ∧ p ≤ 2*nk), 0 < nk → Real.log nk ≤ (5/4)*Real.log n →
      (∀ t ∈ G, SourceMultiContinuationBudget hP (m+k) b n eta s t) →
      s ≤ j → j ≤ k →
      (let R := orderedDistinctPrimeGrid T
       letI hz₁ : ∀ e : R, NeZero e.val.1 := fun e => ⟨(hT _ (mem_orderedDistinctPrimeGrid_fst e.property)).1.ne_zero⟩
       letI hz₂ : ∀ e : R, NeZero e.val.2 := fun e => ⟨(hT _ (mem_orderedDistinctPrimeGrid_snd e.property)).1.ne_zero⟩
       let ρ := fun t : SmoothHistory P hP (m+k) b => ((smoothHistoryWeight hP (m+k) b t).toReal:ℂ)
       let C := fun t : SmoothHistory P hP (m+k) b => actualOffsetAt hP m k b t j
       let D := fun t : SmoothHistory P hP (m+k) b => actualOffsetAt hP m k b t k
       ∑ e : R, (((Finset.univ.filter (fun x : ZMod e.val.1 × ZMod e.val.2 =>
         (1:ℝ)/((e.val.1:ℝ)*e.val.2) < ‖weightedCenteredCross G e.val.1 e.val.2 ρ
           (fun t => (C t:ZMod e.val.1)) (fun t => (D t:ZMod e.val.2)) x.1 x.2‖)).card:ℝ) /
             ((e.val.1:ℝ)*e.val.2))
        ≤ 4*Real.exp (4*eps*Real.log n)) := by
  filter_upwards [actual_multi_two_time_fourier eta eps heta] with n hRaw
  intro P hP h2 m k b G T nk s j hT hnk hlog hG hj hjk
  let R := orderedDistinctPrimeGrid T
  letI hz₁ : ∀ e : R, NeZero e.val.1 := fun e => ⟨(hT _ (mem_orderedDistinctPrimeGrid_fst e.property)).1.ne_zero⟩
  letI hz₂ : ∀ e : R, NeZero e.val.2 := fun e => ⟨(hT _ (mem_orderedDistinctPrimeGrid_snd e.property)).1.ne_zero⟩
  let ρ := fun t : SmoothHistory P hP (m+k) b => ((smoothHistoryWeight hP (m+k) b t).toReal:ℂ)
  let C := fun t : SmoothHistory P hP (m+k) b => actualOffsetAt hP m k b t j
  let D := fun t : SmoothHistory P hP (m+k) b => actualOffsetAt hP m k b t k
  let F (i : CompoundFrequencyIndex) :=
    ‖∑ t ∈ G, ρ t*circlePhase (((i.a:ℝ)/i.p)*C t+((i.b:ℝ)/i.q)*D t)‖^2
  let E (pq : ℕ×ℕ) :=
    ∑ a ∈ nonzeroResidueNumerators pq.1,∑ b ∈ nonzeroResidueNumerators pq.2,
      F ⟨pq.1,pq.2,a,b⟩
  calc
    _ ≤ ∑ e : R,E e.val := Finset.sum_le_sum (fun e _ =>
      centered_nat_pair_marked_character_energy G e.val.1 e.val.2 ρ C D)
    _ = ∑ i ∈ compoundPrimeFrequencyGrid T,F i := by
      rw [Finset.sum_coe_sort]
      exact (compoundPrimeFrequencyGrid_sum T F).symm
    _ ≤ _ := hRaw P hP h2 m k b G j hjk (compoundPrimeFrequencyGrid T) nk s hnk hlog hG hj
      (compoundPrimeFrequencyGrid_good T (2*nk) hT)

#print axioms actual_multi_pair_marked_energy_total
end
end QuantitativePratt
