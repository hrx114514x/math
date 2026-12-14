import Suite.PrattV40QuantitativeObservationPushforward
import Suite.PrattV40QuantitativeAllFourierTests
import Suite.PrattV40QuantitativeHistoryGateTools

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

/-- Single-time actual Fourier energy comes from the same pushforward,
with the second segment identically empty. -/
theorem actual_history_single_time_fourier {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) (m k : ℕ) (b : Pratt.PrattFKLState P)
    (G : Finset (SmoothHistory P hP (m+k) b))
    (F : Finset SingleFrequencyIndex) (L : ℕ) (hL : 0 < L)
    (hF : ∀ i ∈ F, i.Good L) (R : ℝ) (hR : 0 ≤ R) :
    let r := actualTwoTimeRecord hP m k b k
    let U := G.image (fun t => (r t).1)
    (∀ v ∈ U, 0 < v.1 ∧ 2*(L:ℝ)^6 ≤ v.1) →
    (∀ v ∈ U, (endpointMultiplicity P v.1:ℝ) ≤ R) →
    (∑ i ∈ F, ‖∑ t ∈ G, ((smoothHistoryWeight hP (m+k) b t).toReal:ℂ) *
      circlePhase i.angle^((r t).2.1)‖^2) ≤ 2*R*(U.card:ℝ) := by
  intro r U hMN hEM
  let a : ℕ × ℕ → ℕ → ℝ := fun v c =>
    actualTwoTimeBucket hP m k b G k v.1 v.2 c 0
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
  have ha : ∀ v ∈ U, ∀ c < v.1, 0 ≤ a v c ∧ a v c ≤ R/(v.1:ℝ) := by
    intro v hv c hc
    refine ⟨Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg),?_⟩
    have h := actual_two_time_bucket_bound hP h2 m k b G k v.1 v.2 c 0 le_rfl
      (hMN v hv).1 ((hV v hv).symm ▸ (by decide : 0 < (1:ℕ)))
    rw [hV v hv,h1,Nat.cast_one,mul_one,mul_one] at h
    change actualTwoTimeBucket hP m k b G k v.1 v.2 c 0 ≤ _
    rw [hV v hv]
    exact h.trans (div_le_div_of_nonneg_right (hEM v hv) (by positivity))
  have he := actual_two_time_pushforward_sum hP h2 m k b G k (fun _ => (1:ℝ))
  have hid (x : ℝ) : algebraMap ℝ ℝ x = x := rfl
  simp only [hid,mul_one] at he
  have htot : (∑ v ∈ U, ∑ c ∈ Finset.range v.1, a v c) ≤ 1 := by
    have hh : (∑ v ∈ U, ∑ c ∈ Finset.range v.1, a v c) =
        ∑ t ∈ G, (smoothHistoryWeight hP (m+k) b t).toReal := by
      rw [he]
      apply Finset.sum_congr rfl
      intro v hv
      have hh := Finset.sum_product' (Finset.range v.1) (Finset.range v.2)
        (fun c d => actualTwoTimeBucket hP m k b G k v.1 v.2 c d)
      rw [hV v hv] at hh
      rw [hV v hv]
      simpa [Finset.range_one,a,hV v hv] using hh.symm
    rw [hh]
    exact actual_history_weight_real_subprobability hP _ b G
  have h := actual_single_time_all_products_fourier U F L hL hF Prod.fst a R hR hMN ha htot
  refine le_trans ?_ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  let z : (Σ _ : ℕ × ℕ, ℕ × ℕ) → ℂ := fun t => circlePhase i.angle^t.2.1
  have ht := actual_two_time_pushforward_sum hP h2 m k b G k z
  change ‖∑ t ∈ G, algebraMap ℝ ℂ (smoothHistoryWeight hP (m+k) b t).toReal * z (r t)‖^2 = _
  rw [ht]
  congr 2
  apply Finset.sum_congr rfl
  intro v hv
  let g : ℕ → ℕ → ℂ := fun c d => algebraMap ℝ ℂ
    (actualTwoTimeBucket hP m k b G k v.1 v.2 c d) * z ⟨v,(c,d)⟩
  have hh := Finset.sum_product' (Finset.range v.1) (Finset.range v.2) g
  have hv' : v ∈ U := hv
  rw [hV v hv'] at hh
  rw [hV v hv']
  simpa [Finset.range_one,g,z,a,hV v hv'] using hh

#print axioms actual_history_single_time_fourier
end
end QuantitativePratt
