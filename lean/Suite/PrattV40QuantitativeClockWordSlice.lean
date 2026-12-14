import Suite.PrattV40QuantitativeBlockWords

namespace QuantitativePratt
open Classical

/-- Literal identification of each whole clock window in the word
flattening. This is stronger than just pairwise disjointness. -/
theorem list_fixed_width_flatten_slice {α : Type*} (W : List (List α))
    (l : ℕ) (hW : ∀ w ∈ W, w.length = l) (i : ℕ) (hi : i < W.length) :
    W[i]? = some ((W.flatten.drop (i*l)).take l) := by
  induction W generalizing i with
  | nil => simp at hi
  | cons w W ih =>
    have hw : w.length = l := hW w (List.mem_cons_self ..)
    have ht (x : List α) (hx : x ∈ W) := hW x (List.mem_cons_of_mem _ hx)
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,List.flatten_cons,Nat.zero_mul,List.drop_zero,Option.some.injEq]
      calc
        _ = w ++ (W.flatten.take 0) := by simp
        _ = (w ++ W.flatten).take (w.length+0) := (List.take_append 0).symm
        _ = _ := by rw [hw,Nat.add_zero]
    | succ i =>
      have hi' : i < W.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.getElem?_cons_succ,List.flatten_cons,Nat.succ_mul]
      have he : i*l+l = w.length+i*l := by rw [hw,add_comm]
      rw [he,List.drop_append]
      exact ih ht i hi'

theorem actual_clock_block_words_slice {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    (l n : ℕ) (b : Pratt.PrattFKLState P)
    (t : SmoothHistory P hP (smoothBlockLength l n) b) (i : ℕ) (hi : i < n) :
    (smoothBlockWords hP l n b (smoothBlocksFlatten hP l n b t))[i]? =
      some (((smoothHistoryWord hP (smoothBlockLength l n) b t).drop (i*l)).take l) := by
  rw [← smoothBlocksFlatten_word_flatten hP l n b t]
  apply list_fixed_width_flatten_slice
  · exact smoothBlockWords_each_length hP l n b _
  · rwa [smoothBlockWords_length]

#print axioms actual_clock_block_words_slice
end QuantitativePratt

