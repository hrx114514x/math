import Suite.PrattV40QuantitativeObservationPushforward

namespace QuantitativePratt
noncomputable section

def actualOffsetAt {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (m k : ℕ)
    (b : Pratt.PrattFKLState P) (x : SmoothHistory P hP (m+k) b) (j : ℕ) : ℕ :=
  Pratt.wordOffset ((smoothHistoryWord hP (m+k) b x).take j)

theorem actualTwoTimeRecord_offsets_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P) (x : SmoothHistory P hP (m+k) b)
    (j : ℕ) (hj : j ≤ k) :
    let r := actualTwoTimeRecord hP m k b j x
    r.2.1 = actualOffsetAt hP m k b x j ∧
      r.2.1 + r.1.1*r.2.2 = actualOffsetAt hP m k b x k := by
  intro r
  let w := (smoothHistoryWord hP (m+k) b x).take k
  change Pratt.wordOffset (w.take j) = _ ∧ Pratt.wordOffset (w.take j) +
    Pratt.wordMultiplier (w.take j)*Pratt.wordOffset (w.drop j) = Pratt.wordOffset w
  constructor
  · unfold actualOffsetAt
    simp [w,List.take_take,min_eq_left hj]
  · rw [← word_offset_append,List.take_append_drop]

theorem actualTwoTimeRecord_second_offset_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P) (x : SmoothHistory P hP (m+k) b)
    (j : ℕ) (hj : j < k) : 0 < (actualTwoTimeRecord hP m k b j x).2.2 := by
  let w := (smoothHistoryWord hP (m+k) b x).take k
  have hw : w.length = k := by
    dsimp [w]
    rw [List.length_take,smoothHistoryWord_length,min_eq_left (by omega)]
  have hlen : 0 < (w.drop j).length := by rw [List.length_drop,hw]; omega
  change 0 < Pratt.wordOffset (w.drop j)
  cases h : w.drop j with
  | nil => simp [h] at hlen
  | cons c v => simp [Pratt.wordOffset_cons]

#print axioms actualTwoTimeRecord_offsets_eq
#print axioms actualTwoTimeRecord_second_offset_pos
end
end QuantitativePratt
