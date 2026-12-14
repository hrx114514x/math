import Suite.PrattV40QuantitativeObservationPushforward
import Suite.PrattV40QuantitativeAllFourierTests

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section
open Classical

/-- Same-prime two-time statistic of the genuine full continuation law.
Only product profile size, arithmetic divisibility and the cutoff are
inputs. Later restrictions remain in the actual history weights. -/
theorem actual_same_prime_two_time_bound {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) (m k : ℕ) (b : Pratt.PrattFKLState P)
    (G : Finset (SmoothHistory P hP (m+k) b)) (j p x : ℕ) (hj : j ≤ k)
    (hp : p.Prime) (R : ℝ) (hR : 0 ≤ R) :
    let f := actualTwoTimeRecord hP m k b j
    let U := G.image (fun t => (f t).1)
    (∀ v ∈ U, ¬p ∣ v.1) →
    (∀ v ∈ U, p ≤ v.1 ∧ 0 < v.2) →
    (∀ v ∈ U, (endpointMultiplicity P v.1:ℝ)*endpointMultiplicity P v.2 ≤ R) →
    (∑ t ∈ G, (smoothHistoryWeight hP (m+k) b t).toReal *
      (if 0 < (f t).2.2 ∧ (f t).2.1 ≡ x [MOD p] ∧
        (f t).2.1 + (f t).1.1 * (f t).2.2 ≡ x [MOD p] then (1:ℝ) else 0)) ≤
      2*R*(U.card:ℝ)/(p:ℝ)^2 := by
  intro f U hd hMN hEM
  let z : (Σ _ : ℕ × ℕ, ℕ × ℕ) → ℝ := fun t =>
    if 0 < t.2.2 ∧ t.2.1 ≡ x [MOD p] ∧ t.2.1 + t.1.1*t.2.2 ≡ x [MOD p] then 1 else 0
  let a : ℕ × ℕ → ℕ × ℕ → ℝ := fun v cd =>
    actualTwoTimeBucket hP m k b G j v.1 v.2 cd.1 cd.2
  have he := actual_two_time_pushforward_sum hP h2 m k b G j z
  have hid (r : ℝ) : algebraMap ℝ ℝ r = r := rfl
  simp only [hid] at he
  change (∑ t ∈ G, (smoothHistoryWeight hP (m+k) b t).toReal * z (f t)) ≤ _
  rw [he]
  have h := same_prime_all_products_mass U p x hp Prod.fst Prod.snd R hR hd
    (fun v hv => (hMN v hv).1) (fun v hv => (hMN v hv).2) a
    (fun v hv cd => (actual_two_time_bucket_bound hP h2 m k b G j v.1 v.2 cd.1 cd.2 hj
      (hp.pos.trans_le (hMN v hv).1) (hMN v hv).2).trans
        (div_le_div_of_nonneg_right (hEM v hv) (by positivity)))
  refine le_trans ?_ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro cd _
  dsimp [z,a]
  split_ifs <;> simp

#print axioms actual_same_prime_two_time_bound
end
end QuantitativePratt
