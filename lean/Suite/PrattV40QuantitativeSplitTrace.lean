import Suite.PrattV40QuantitativeVirtualTrace
import Suite.PrattV40QuantitativeTargetMass

namespace QuantitativePratt
open scoped BigOperators

theorem normalized_trace_drop {P : Finset ℕ} {w : List ℕ} {z : P → ℕ}
    {t : List (P → ℕ)} (ht : NormalizedTrace P w z t) (j : ℕ) (hj : j ≤ w.length) :
    NormalizedTrace P (w.drop j) z (t.drop j) := by
  induction ht generalizing j with
  | nil z =>
    have h0 : j = 0 := by simpa using hj
    subst j
    exact NormalizedTrace.nil z
  | @cons w z tail m a q ha step next ih =>
    cases j with
    | zero => exact NormalizedTrace.cons m a q ha step next
    | succ j => exact ih j (Nat.le_of_succ_le_succ hj)

theorem normalized_trace_has_head {P : Finset ℕ} {w : List ℕ} {z : P → ℕ}
    {t : List (P → ℕ)} (ht : NormalizedTrace P w z t) :
    ∃ a : P → ℕ, t.head? = some a := by
  cases ht <;> exact ⟨_,rfl⟩

theorem normalized_smooth_trace_decode {P : Finset ℕ} {w u : List ℕ} {z zz : P → ℕ}
    {t tt : List (P → ℕ)}
    (h : NormalizedTrace P w z t) (hh : NormalizedTrace P u zz tt)
    (hU : ∀ a ∈ t, ∀ p : P, ¬p.val ∣ a p) (hUU : ∀ a ∈ tt, ∀ p : P, ¬p.val ∣ a p)
    (hM : ∀ m ∈ w, 2 ≤ m ∧ ∀ p, p.Prime → p ∣ m → p ∈ P)
    (hMM : ∀ m ∈ u, 2 ≤ m ∧ ∀ p, p.Prime → p ∣ m → p ∈ P)
    (heM : Pratt.wordMultiplier w = Pratt.wordMultiplier u)
    (heC : Pratt.wordOffset w = Pratt.wordOffset u) : w = u := by
  obtain ⟨a,ha⟩ := normalized_trace_has_head h
  obtain ⟨b,hb⟩ := normalized_trace_has_head hh
  exact Pratt.residueWord_decode
    (normalized_trace_is_residue_word h ha hU hM)
    (normalized_trace_is_residue_word hh hb hUU hMM) heM heC

theorem normalized_smooth_trace_split_decode {P : Finset ℕ} {w u : List ℕ} {z zz : P → ℕ}
    {t tt : List (P → ℕ)} (j : ℕ) (hj : j ≤ w.length) (hjj : j ≤ u.length)
    (h : NormalizedTrace P w z t) (hh : NormalizedTrace P u zz tt)
    (hU : ∀ a ∈ t, ∀ p : P, ¬p.val ∣ a p) (hUU : ∀ a ∈ tt, ∀ p : P, ¬p.val ∣ a p)
    (hM : ∀ m ∈ w, 2 ≤ m ∧ ∀ p, p.Prime → p ∣ m → p ∈ P)
    (hMM : ∀ m ∈ u, 2 ≤ m ∧ ∀ p, p.Prime → p ∣ m → p ∈ P)
    (hM1 : Pratt.wordMultiplier (w.take j) = Pratt.wordMultiplier (u.take j))
    (hC1 : Pratt.wordOffset (w.take j) = Pratt.wordOffset (u.take j))
    (hM2 : Pratt.wordMultiplier (w.drop j) = Pratt.wordMultiplier (u.drop j))
    (hC2 : Pratt.wordOffset (w.drop j) = Pratt.wordOffset (u.drop j)) : w = u := by
  obtain ⟨a,_,ha⟩ := normalized_trace_take h j hj
  obtain ⟨b,_,hb⟩ := normalized_trace_take hh j hjj
  have hpre := normalized_smooth_trace_decode ha hb
    (fun a ha => hU a (List.mem_of_mem_take ha)) (fun a ha => hUU a (List.mem_of_mem_take ha))
    (fun m hm => hM m (List.mem_of_mem_take hm)) (fun m hm => hMM m (List.mem_of_mem_take hm)) hM1 hC1
  have hsuf := normalized_smooth_trace_decode (normalized_trace_drop h j hj) (normalized_trace_drop hh j hjj)
    (fun a ha => hU a (List.mem_of_mem_drop ha)) (fun a ha => hUU a (List.mem_of_mem_drop ha))
    (fun m hm => hM m (List.mem_of_mem_drop hm)) (fun m hm => hMM m (List.mem_of_mem_drop hm)) hM2 hC2
  rw [← List.take_append_drop j w, ← List.take_append_drop j u, hpre, hsuf]

theorem word_offset_append (u v : List ℕ) :
    Pratt.wordOffset (u++v) = Pratt.wordOffset u + Pratt.wordMultiplier u * Pratt.wordOffset v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, Pratt.wordOffset_cons, Pratt.wordMultiplier_cons, ih]
    ring

#print axioms normalized_smooth_trace_split_decode
#print axioms word_offset_append
end QuantitativePratt
