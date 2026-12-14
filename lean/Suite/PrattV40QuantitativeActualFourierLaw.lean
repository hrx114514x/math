import Suite.PrattV40QuantitativeObservationPushforward
import Suite.PrattV40QuantitativeActualFourier
import Suite.PrattV40QuantitativeHistoryGateTools

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section
open Classical

/-- Actual two-time Fourier energy, after the real history pushforward.
The only inputs beyond the true path law are the arithmetic product
profile and sieve length. -/
theorem actual_history_two_time_fourier {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) (m k : ℕ) (b : Pratt.PrattFKLState P)
    (G : Finset (SmoothHistory P hP (m+k) b)) (j : ℕ) (hj : j ≤ k)
    (F : Finset CompoundFrequencyIndex) (L : ℕ) (hL : 0 < L)
    (hF : ∀ i ∈ F, i.Good L) (R : ℝ) (hR : 0 ≤ R) :
    let r := actualTwoTimeRecord hP m k b j
    let U := G.image (fun t => (r t).1)
    (∀ v ∈ U, 0 < v.1 ∧ 0 < v.2 ∧ 2*(L:ℝ)^6 ≤ v.1) →
    (∀ v ∈ U, (endpointMultiplicity P v.1:ℝ)*endpointMultiplicity P v.2 ≤ R) →
    (∑ i ∈ F, ‖∑ t ∈ G, ((smoothHistoryWeight hP (m+k) b t).toReal:ℂ) *
      circlePhase (((i.a:ℝ)/i.p)*(r t).2.1 +
        ((i.b:ℝ)/i.q)*(((r t).2.1:ℝ)+(r t).1.1*(r t).2.2))‖^2)
      ≤ 4*R*(U.card:ℝ) := by
  intro r U hMN hEM
  let a : ℕ × ℕ → ℕ → ℕ → ℝ := fun v d c =>
    actualTwoTimeBucket hP m k b G j v.1 v.2 c d
  have ha : ∀ v ∈ U, ∀ d < v.2, ∀ c < v.1, 0 ≤ a v d c ∧
      a v d c ≤ R/((v.1:ℝ)*v.2) := by
    intro v hv d hd c hc
    exact ⟨Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg),
      (actual_two_time_bucket_bound hP h2 m k b G j v.1 v.2 c d hj
        (hMN v hv).1 (hMN v hv).2.1).trans
        (div_le_div_of_nonneg_right (hEM v hv) (by positivity))⟩
  have he := actual_two_time_pushforward_sum hP h2 m k b G j (fun _ => (1:ℝ))
  have hid (r : ℝ) : algebraMap ℝ ℝ r = r := rfl
  simp only [hid, mul_one] at he
  have htot : (∑ v ∈ U, ∑ d ∈ Finset.range v.2, ∑ c ∈ Finset.range v.1, a v d c) ≤ 1 := by
    have hh : (∑ v ∈ U, ∑ d ∈ Finset.range v.2, ∑ c ∈ Finset.range v.1, a v d c) =
        ∑ t ∈ G, (smoothHistoryWeight hP (m+k) b t).toReal := by
      rw [he]
      apply Finset.sum_congr rfl
      intro v _
      exact (Finset.sum_comm (s := Finset.range v.2) (t := Finset.range v.1)
        (f := a v)).trans (Finset.sum_product' (Finset.range v.1) (Finset.range v.2)
          (fun c d => a v d c)).symm
    rw [hh]
    exact actual_history_weight_real_subprobability hP _ b G
  have h := actual_two_time_all_products_fourier U F L hL hF Prod.fst Prod.snd a R hR hMN ha htot
  refine le_trans ?_ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  let z : (Σ _ : ℕ × ℕ, ℕ × ℕ) → ℂ := fun t =>
    circlePhase (((i.a:ℝ)/i.p)*t.2.1 + ((i.b:ℝ)/i.q)*((t.2.1:ℝ)+t.1.1*t.2.2))
  have ht := actual_two_time_pushforward_sum hP h2 m k b G j z
  change ‖∑ t ∈ G, algebraMap ℝ ℂ (smoothHistoryWeight hP (m+k) b t).toReal * z (r t)‖^2 = _
  rw [ht]
  congr 2
  apply Finset.sum_congr rfl
  intro v _
  let g : ℕ → ℕ → ℂ := fun c d => algebraMap ℝ ℂ (a v d c) * z ⟨v,(c,d)⟩
  exact (Finset.sum_product' (Finset.range v.1) (Finset.range v.2) g).trans
    (Finset.sum_comm (s := Finset.range v.1) (t := Finset.range v.2) (f := g))

#print axioms actual_history_two_time_fourier
end
end QuantitativePratt
