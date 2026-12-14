import Suite.PrattV40QuantitativeActualCylinder
import Suite.PrattV40QuantitativeHistoryPrefixImage
import Suite.PrattV40QuantitativeHistorySplitWords

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section
open Classical

/-- Coefficient of the literal Fourier pushforward, with all later
qualifying conditions retained, for two times j≤k. -/
def actualTwoTimeBucket {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (m k : ℕ)
    (b : Pratt.PrattFKLState P)
    (G : Finset (SmoothHistory P hP (m+k) b)) (j M N C D : ℕ) : ℝ :=
  ∑ x ∈ G.filter (fun x =>
    let w := (smoothHistoryWord hP (m+k) b x).take k
    Pratt.wordMultiplier (w.take j) = M ∧ Pratt.wordMultiplier (w.drop j) = N ∧
      Pratt.wordOffset (w.take j) = C ∧ Pratt.wordOffset (w.drop j) = D),
    (smoothHistoryWeight hP (m+k) b x).toReal

/-- Actual literal pointwise bound on the two-time coefficient. The
future event cannot add mass and no assumption of time independence
or product-offset weights is needed. -/
theorem actual_two_time_bucket_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P)
    (m k : ℕ) (b : Pratt.PrattFKLState P)
    (G : Finset (SmoothHistory P hP (m+k) b)) (j M N C D : ℕ)
    (hj : j ≤ k) (hM : 0 < M) (hN : 0 < N) :
    actualTwoTimeBucket hP m k b G j M N C D ≤
      ((endpointMultiplicity P M : ℝ) * endpointMultiplicity P N) / ((M : ℝ)*N) := by
  unfold actualTwoTimeBucket
  refine (actual_history_prefix_image_real_mass hP m k b _).trans ?_
  apply actual_two_segment_cylinder_mass hP h2 k b _ j M N C D hj hM hN
  intro y hy
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  have h := (Finset.mem_filter.mp ht).2
  dsimp only at h
  rw [splitSmoothHistory_word_take hP m k b t] at h
  exact h

#print axioms actual_two_time_bucket_bound
end
end QuantitativePratt
