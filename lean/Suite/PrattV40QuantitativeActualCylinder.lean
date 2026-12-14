import Suite.PrattV40QuantitativeTwoSegmentMass
import Suite.PrattV40QuantitativeLiteralLight
import Suite.PrattV40QuantitativeHistoryEntropy

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 1000000 in
/-- Genuine virtual or original history weight at fixed two-segment
products and offsets. No independent path weights are supplied. -/
theorem actual_two_segment_cylinder_mass {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) (k : ℕ) (b : Pratt.PrattFKLState P)
    (X : Finset (SmoothHistory P hP k b))
    (j M N C D : ℕ) (hj : j ≤ k) (hM : 0 < M) (hN : 0 < N)
    (hX : ∀ x ∈ X,
      let w := smoothHistoryWord hP k b x
      Pratt.wordMultiplier (w.take j) = M ∧ Pratt.wordMultiplier (w.drop j) = N ∧
      Pratt.wordOffset (w.take j) = C ∧ Pratt.wordOffset (w.drop j) = D) :
    (∑ x ∈ X, (smoothHistoryWeight hP k b x).toReal) ≤
      ((endpointMultiplicity P M : ℝ) * endpointMultiplicity P N) / ((M : ℝ)*N) := by
  classical
  let Y := X.image (smoothHistoryEncoding hP k b)
  have H := fixed_two_segment_cylinder_mass P (fun p => hP p.val p.property)
    (normalizedFKLState b) Y j M N C D hM hN (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      refine ⟨smoothHistory_normalizedTrace hP k b x, ?_, normalizedFKLState_bounds hP _,
        ?_, ?_, ?_, hX x hx⟩
      · change ((smoothHistoryStates hP k b x).map normalizedFKLState).head? =
          some (normalizedFKLState b)
        rw [List.head?_map,smoothHistoryStates_head]
        rfl
      · intro z hz p
        obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
        have hb := normalizedFKLState_bounds hP c p
        exact Nat.not_dvd_of_pos_of_lt hb.1 hb.2
      · intro m hm
        exact ⟨smoothHistoryWord_all_ge_two hP h2 k b x m hm,
          smoothHistoryWord_prime_support hP k b x m hm⟩
      · change j ≤ (smoothHistoryWord hP k b x).length
        rwa [smoothHistoryWord_length])
  dsimp only [Y] at H
  rw [Finset.sum_image (fun _ _ _ _ h => smoothHistoryEncoding_injective hP k b h)] at H
  have hEq : ∀ x : SmoothHistory P hP k b, (smoothHistoryWeight hP k b x).toReal =
      (1:ℝ)/Pratt.wordMultiplier (smoothHistoryEncoding hP k b x).1 := by
    intro x
    rw [smoothHistoryWeight_eq_reciprocal, ENNReal.toReal_ofReal (by positivity)]
    rfl
  simpa only [hEq] using H

#print axioms actual_two_segment_cylinder_mass
end
end QuantitativePratt
