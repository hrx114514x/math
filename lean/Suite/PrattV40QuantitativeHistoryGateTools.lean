import Suite.PrattV40QuantitativeHistoryEntropy
import Suite.PrattV40QuantitativeVirtualTrace

namespace QuantitativePratt
open scoped BigOperators ENNReal
noncomputable section

theorem actual_history_offset_avoids_start {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (k : ℕ) (b : Pratt.PrattFKLState P)
    (x : SmoothHistory P hP k b) (p : P) (hp : p.val ∉ L)
    (hLow : ∀ m ∈ smoothHistoryWord hP k b x, ∀ q, q.Prime → q ∣ m → q ∈ L)
    (j : ℕ) (hj : j ≤ (smoothHistoryWord hP k b x).length) :
    ¬Pratt.wordOffset ((smoothHistoryWord hP k b x).take j) ≡ normalizedFKLState b p [MOD p.val] := by
  have hprime := hP p.val p.property
  have hnodvd (w : List ℕ) (h : ∀ m ∈ w, ¬p.val ∣ m) :
      ¬p.val ∣ Pratt.wordMultiplier w := by
    induction w with
    | nil => simpa only [Pratt.wordMultiplier_nil] using hprime.not_dvd_one
    | cons m w ih =>
      rw [Pratt.wordMultiplier_cons,hprime.dvd_mul]
      exact not_or.mpr ⟨h m (List.mem_cons_self ..), ih (fun a ha => h a (List.mem_cons_of_mem _ ha))⟩
  have hh := smoothHistory_normalizedTrace hP k b x
  apply normalized_trace_avoid_every_prefix hh ?_ p hprime ?_ ?_ j hj
  · rw [List.head?_map,smoothHistoryStates_head]
    rfl
  · intro a ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    have hb := normalizedFKLState_bounds hP c p
    apply Nat.not_dvd_of_pos_of_lt hb.1 hb.2
  · exact hnodvd _ (fun m hm hd => hp (hLow m hm p.val hprime hd))

theorem actual_history_weight_real_subprobability {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (k : ℕ) (b : Pratt.PrattFKLState P)
    (G : Finset (SmoothHistory P hP k b)) :
    (∑ x ∈ G, (smoothHistoryWeight hP k b x).toReal) ≤ 1 := by
  have ht := ENNReal.sum_le_tsum G (f := smoothHistoryWeight hP k b)
  rw [smoothHistoryLaw_total] at ht
  have hz (x) : smoothHistoryWeight hP k b x ≠ ⊤ := by
    rw [smoothHistoryWeight_eq_reciprocal]
    exact ENNReal.ofReal_ne_top
  rw [← ENNReal.toReal_sum (fun x _ => hz x)]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top ht

#print axioms actual_history_offset_avoids_start
#print axioms actual_history_weight_real_subprobability
end
end QuantitativePratt
