import Suite.PrattResumeEarlyMassWordDecomposition
import Suite.PrattResumeAffinePath

namespace Pratt
open Set Classical
noncomputable section
set_option maxHeartbeats 4000000

def prattEarlyBacktrace (q : ℕ) : List ℕ → List ℕ
  | [] => []
  | m::u => prattEarlyBacktrace (m*q+1) u ++ [q]

theorem pratt_early_backtrace_append (q : ℕ) (u v : List ℕ) :
    prattEarlyBacktrace q (u++v)=
      prattEarlyBacktrace (readPrimePath q u) v++prattEarlyBacktrace q u := by
  induction u generalizing q with
  | nil => simp [prattEarlyBacktrace,readPrimePath]
  | cons m u ih =>
    simp only [List.cons_append,prattEarlyBacktrace,readPrimePath,ih,List.append_assoc]

@[simp] theorem pratt_early_backtrace_length (q : ℕ) (u : List ℕ) :
    (prattEarlyBacktrace q u).length=u.length := by
  induction u generalizing q with
  | nil => simp [prattEarlyBacktrace]
  | cons m u ih => simp [prattEarlyBacktrace,ih]

theorem pratt_early_actual_word_read {q p : ℕ} {u : List ℕ} (h : PrattEarlyActualWord q p u) :
    readPrimePath q u=p := by
  induction h with
  | empty q => rfl
  | cons _ _ _ _ ih => exact ih

theorem pratt_early_actual_word_append {q p r : ℕ} {u v : List ℕ}
    (h : PrattEarlyActualWord q p u) (h' : PrattEarlyActualWord p r v) :
    PrattEarlyActualWord q r (u++v) := by
  induction h generalizing r v with
  | empty q => exact h'
  | cons hq hr hm _ ih => exact PrattEarlyActualWord.cons hq hr hm (ih h')

/-- Exact surjection onto the original backwards sample: the witness
contains the actual multiplier word, not merely the same chain length. -/
theorem pratt_early_finite_words_backtrace_witness (k p : ℕ) (hp : p.Prime) (v : List ℕ)
    (hv : v∈prattEarlyChainWords k p) :
    ∃ q u, q.Prime ∧ PrattEarlyActualWord q p u ∧ prattEarlyBacktrace q u=v := by
  induction k generalizing p v with
  | zero =>
    have E : v=[] := by simpa [prattEarlyChainWords] using hv
    exact ⟨p,[],hp,PrattEarlyActualWord.empty p,E.symm⟩
  | succ k ih =>
    change v∈insert [] ((p-1).primeFactors.biUnion
      (fun q=>(prattEarlyChainWords k q).image (List.cons q))) at hv
    rcases Finset.mem_insert.mp hv with E|H
    · exact ⟨p,[],hp,PrattEarlyActualWord.empty p,E.symm⟩
    · obtain ⟨q,hq,W⟩ := Finset.mem_biUnion.mp H
      obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp W
      obtain ⟨hqP,hD,hNe⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨m,hm⟩ := hD
      have hm0 : 0<m := by
        by_contra! h
        have : m=0 := by omega
        simp [this] at hm
        exact hNe hm
      have hEq : m*q+1=p := by rw [Nat.mul_comm]; have := hp.two_le; omega
      obtain ⟨r,u,hr,hU,hB⟩ := ih q hqP v hv'
      have hStep : PrattEarlyActualWord q p [m] :=
        PrattEarlyActualWord.cons hqP (hEq ▸ hp) hm0 (hEq ▸ PrattEarlyActualWord.empty p)
      refine ⟨r,u++[m],hr,pratt_early_actual_word_append hU hStep,?_⟩
      rw [pratt_early_backtrace_append,pratt_early_actual_word_read hU,hB]
      simp [prattEarlyBacktrace]

private theorem pratt_early_actual_word_split_last {q p m : ℕ} {u : List ℕ} (H : PrattEarlyActualWord q p (u++[m])) :
    PrattEarlyActualWord q (readPrimePath q u) u ∧
    PrattEarlyActualWord (readPrimePath q u) p [m] := by
    induction u generalizing q with
    | nil => exact ⟨PrattEarlyActualWord.empty q,H⟩
    | cons n u inner =>
      cases H with
      | cons hq hr hn tail =>
        obtain ⟨pre,last⟩ := inner tail
        exact ⟨PrattEarlyActualWord.cons hq hr hn pre,last⟩
  
/-- Conversely, no reconstructed prime word is lost from the original
backwards enumeration once its finite budget covers its length. -/
theorem pratt_early_backtrace_mem {q p : ℕ} {u : List ℕ}
    (h : PrattEarlyActualWord q p u) (hp : p.Prime) :
    ∀ k, u.length≤k → prattEarlyBacktrace q u∈prattEarlyChainWords k p := by
  have mono : ∀ k p, []∈prattEarlyChainWords k p := by
    intro k p
    cases k <;> simp [prattEarlyChainWords]
  have hAdd (k r p : ℕ) (v : List ℕ) (hv : v∈prattEarlyChainWords k r)
      (hR : r∈(p-1).primeFactors) : r::v∈prattEarlyChainWords (k+1) p := by
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨r,hR,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩)
  induction u using List.reverseRecOn generalizing p with
  | nil => exact fun k _=>mono k p
  | append_singleton u m ih =>
    obtain ⟨hU,hS⟩ := pratt_early_actual_word_split_last h
    let r := readPrimePath q u
    have hB : r∈(p-1).primeFactors := by
      cases hS with
      | cons hR hP hm hTail =>
        cases hTail
        exact Nat.mem_primeFactors.mpr
          ⟨hR,by rw [Nat.add_sub_cancel]; exact dvd_mul_left _ _,by have := hP.two_le; omega⟩
    have hR := Nat.prime_of_mem_primeFactors hB
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k =>
      have hL : u.length≤k := by simp only [List.length_append,List.length_singleton] at hk; omega
      rw [pratt_early_backtrace_append]
      change r::prattEarlyBacktrace q u∈prattEarlyChainWords (k+1) p
      exact hAdd k r p _ (ih hU hR k hL) hB

#print axioms pratt_early_finite_words_backtrace_witness
#print axioms pratt_early_backtrace_mem
end
end Pratt
