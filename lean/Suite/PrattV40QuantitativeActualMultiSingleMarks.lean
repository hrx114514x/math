import Suite.PrattV40QuantitativeMultiSingleFourier
import Suite.PrattV40QuantitativeNatMarkedEnergy

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 600000 in
/-- All target-prime marks at one source time from the genuine weighted
continuation law. The 32 factor is Parseval's 16 times the real sieve 2. -/
theorem actual_multi_single_marked_energy_total (eta eps : ℝ) (heta : eta < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ P (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) m k b
      (G : Finset (SmoothHistory P hP (m+k) b)) (T : Finset ℕ) (nk s : ℕ)
      (hT : ∀ p ∈ T, p.Prime ∧ p ≤ 2*nk), 0 < nk → Real.log nk ≤ (5/4)*Real.log n →
      (∀ t ∈ G, SourceMultiContinuationBudget hP (m+k) b n eta s t) →
      s ≤ k →
      (letI hz : ∀ p : T, NeZero p.val := fun p => ⟨(hT p.val p.property).1.ne_zero⟩
       let ρ := fun t : SmoothHistory P hP (m+k) b => ((smoothHistoryWeight hP (m+k) b t).toReal:ℂ)
       let C := fun t : SmoothHistory P hP (m+k) b => actualOffsetAt hP m k b t k
       ∑ p : T, (((Finset.univ.filter (fun x : ZMod p.val => (1:ℝ)/(4*p.val) <
         ‖weightedCenteredSingle G p.val ρ (fun t => (C t:ZMod p.val)) x‖)).card:ℝ)/p.val)
        ≤ 32*Real.exp (4*eps*Real.log n)) := by
  filter_upwards [actual_multi_single_time_fourier eta eps heta] with n hRaw
  intro P hP h2 m k b G T nk s hT hnk hlog hG hk
  letI hz : ∀ p : T, NeZero p.val := fun p => ⟨(hT p.val p.property).1.ne_zero⟩
  let ρ := fun t : SmoothHistory P hP (m+k) b => ((smoothHistoryWeight hP (m+k) b t).toReal:ℂ)
  let C := fun t : SmoothHistory P hP (m+k) b => actualOffsetAt hP m k b t k
  let E := fun p : ℕ => ∑ a ∈ nonzeroResidueNumerators p,
    ‖∑ t ∈ G, ρ t * circlePhase (((a:ℝ)/p)*C t)‖^2
  have hE : (∑ p ∈ T,E p) ≤ 2*Real.exp (4*eps*Real.log n) := by
    let f := fun i : SingleFrequencyIndex =>
      ‖∑ t ∈ G, ρ t*circlePhase (((i.a:ℝ)/i.p)*C t)‖^2
    have hh := hRaw P hP h2 m k b G (singlePrimeFrequencyGrid T) nk s hnk hlog hG hk
      (singlePrimeFrequencyGrid_good T (2*nk) hT)
    have hEq : (∑ p ∈ T,E p) = ∑ i ∈ singlePrimeFrequencyGrid T,f i := by
      exact (singlePrimeFrequencyGrid_sum T f).symm
    rw [hEq]
    have hphase (a : ℝ) (j : ℕ) : circlePhase (a*j) = circlePhase a^j := by
      rw [mul_comm,circlePhase_pow]
    simpa only [f,ρ,C,SingleFrequencyIndex.angle,hphase] using hh
  calc
    _ ≤ ∑ p : T,16*E p.val := Finset.sum_le_sum (fun p _ =>
      centered_nat_single_marked_character_energy G p.val ρ C)
    _ = 16*∑ p ∈ T,E p := by rw [← Finset.mul_sum,Finset.sum_coe_sort]
    _ ≤ _ := by nlinarith
#print axioms actual_multi_single_marked_energy_total
end
end QuantitativePratt
