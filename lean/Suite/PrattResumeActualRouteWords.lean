import Suite.PrattResumePostFrontier
import Suite.PrattResumeAffinePath

namespace Pratt

def primePathTrace (q : ℕ) : List ℕ → List ℕ
  | [] => []
  | m::w => primePathTrace (m*q+1) w ++ [q]

theorem readPrimePath_append (q : ℕ) (u v : List ℕ) :
    readPrimePath q (u++v)=readPrimePath (readPrimePath q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons m u ih => exact ih (m*q+1)

theorem primePathTrace_append (q : ℕ) (u v : List ℕ) :
    primePathTrace q (u++v)=primePathTrace (readPrimePath q u) v++primePathTrace q u := by
  induction u generalizing q with
  | nil => simp [readPrimePath,primePathTrace]
  | cons m u ih => simp [readPrimePath,primePathTrace,ih,List.append_assoc]

theorem primePathTrace_root (q : ℕ) (w : List ℕ) :
    ((primePathTrace q w).reverse++[readPrimePath q w]).head?=some q := by
  cases w <;> simp [primePathTrace,readPrimePath]

theorem primePathTrace_next (q m : ℕ) (w : List ℕ) :
    (((primePathTrace q (m::w)).reverse++[readPrimePath q (m::w)]).drop 1).head?=some (m*q+1) := by
  simpa [primePathTrace,readPrimePath] using primePathTrace_root (m*q+1) w

/-- Every actual word with prime prefixes in the quadratic window is a
    true route under the manuscript's predecessor relation. -/
theorem primePath_word_actual_route (Q q : ℕ) (w : List ℕ)
    (hWin : ∀ i ≤ w.length,Q<readPrimePath q (w.take i) ∧
      readPrimePath q (w.take i)≤Q*Q ∧ (readPrimePath q (w.take i)).Prime)
    (hM : ∀ m∈w,0<m) :
    LabelledRoute (lowWindowPrimeLink Q) q (readPrimePath q w) (primePathTrace q w) := by
  induction w using List.reverseRecOn with
  | nil => exact LabelledRoute.empty
  | append_singleton u m ih =>
    have hU (i : ℕ) (hi : i≤u.length) :
        Q<readPrimePath q (u.take i) ∧ readPrimePath q (u.take i)≤Q*Q ∧
          (readPrimePath q (u.take i)).Prime := by
      have H := hWin i (by simp only [List.length_append,List.length_singleton]; omega)
      rwa [List.take_append_of_le_length hi] at H
    let p := readPrimePath q u
    have hp := hU u.length le_rfl
    rw [List.take_length] at hp
    have hm := hM m (by simp)
    have ht := hWin (u.length+1) (by simp)
    have E : (u++[m]).take (u.length+1)=u++[m] := by
      rw [← show (u++[m]).length=u.length+1 by simp,List.take_length]
    rw [E,readPrimePath_append] at ht
    change Q<m*p+1 ∧ m*p+1≤Q*Q ∧ (m*p+1).Prime at ht
    have hEdge : lowWindowPrimeLink Q p (m*p+1) := by
      refine ⟨hp.1,ht.2.1,?_⟩
      rw [children,Nat.mem_primeFactors]
      simp only [Nat.add_sub_cancel]
      exact ⟨hp.2.2,dvd_mul_left p m,Nat.mul_ne_zero hm.ne' hp.2.2.ne_zero⟩
    have hSub := ih hU (fun k hk=>hM k (List.mem_append_left _ hk))
    rw [primePathTrace_append,readPrimePath_append]
    exact LabelledRoute.grow hSub hEdge

/-- Recovering the first edge from the unique low-window route rules out
    mergers between any two different first multipliers. -/
theorem pratt_distinct_first_multipliers_no_merge (Q q m n : ℕ)
    (u v : List ℕ) (hq : 0<q) (hne : m≠n)
    (hU : LabelledRoute (lowWindowPrimeLink Q) q (readPrimePath q (m::u)) (primePathTrace q (m::u)))
    (hV : LabelledRoute (lowWindowPrimeLink Q) q (readPrimePath q (n::v)) (primePathTrace q (n::v))) :
    readPrimePath q (m::u)≠readPrimePath q (n::v) := by
  intro E
  have hV' : LabelledRoute (lowWindowPrimeLink Q) q (readPrimePath q (m::u)) (primePathTrace q (n::v)) := E ▸ hV
  have H := lowWindow_prime_route_unique hU hV'
  have Hleft := primePathTrace_next q m u
  have Hright := primePathTrace_next q n v
  rw [H,E,Hright] at Hleft
  have He := Nat.add_right_cancel (Option.some.inj Hleft)
  exact hne ((Nat.mul_right_cancel_iff hq).mp He).symm

#print axioms primePath_word_actual_route
#print axioms pratt_distinct_first_multipliers_no_merge
end Pratt
