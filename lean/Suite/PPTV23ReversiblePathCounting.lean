import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LeanSuite.PPTSlot

/-- Every nearest-neighbor walk between marked sides crosses the
specific designated edge, even with backtracking or stays. -/
theorem nearest_neighbor_crossing (w : ℕ→ℕ) (n e : ℕ)
    (step : ∀ i<n,w (i+1)≤w i+1)
    (lo : w 0<e) (hi : e≤w n) :
    ∃ i<n,w i+1=e ∧ w (i+1)=e := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : e≤w n
    · obtain ⟨i,hn,h0,h1⟩ := ih (fun i hi => step i (Nat.lt_succ_of_lt hi)) h
      exact ⟨i, Nat.lt_succ_of_lt hn,h0,h1⟩
    · have z := step n (Nat.lt_succ_self n)
      exact ⟨n,Nat.lt_succ_self n,by omega,by omega⟩

/-- A minimal path of l ordinary site-jumps to a site l higher is
literally all forward. Surviving terms in the source's small-rate
limit therefore have the right ordering. -/
theorem nearest_neighbor_equal_distance (w : ℕ→ℕ) (n : ℕ)
    (step : ∀ i<n,w (i+1)≤w i+1)
    (exactly : w n=w 0+n) :
    ∀ i≤n,w i=w 0+i := by
  induction n with
  | zero =>
    intro i e
    have h : i=0 := by omega
    simp [h]
  | succ n ih =>
    have b : ∀ i≤n,w i≤w 0+i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro h
        have ub := ih (Nat.le_of_succ_le h)
        have q := step i (by omega)
        omega
    have d : w n=w 0+n := by
      have z := step n (Nat.lt_succ_self n)
      have c := b n le_rfl
      omega
    intro i hi
    by_cases h : i=n+1
    · simpa [h] using exactly
    · apply ih (fun j hj => step j (by omega)) d i (by omega)

theorem designated_edge_on_gap (w : ℕ→ℕ) (n K j : ℕ)
    (step : ∀ i<n,w (i+1)≤w i+1)
    (lo : w 0<j*K) (hi : j*K≤w n) :
    ∃ i<n,w i+1=j*K ∧ w (i+1)=j*K :=
  nearest_neighbor_crossing w n (j*K) step lo hi

#print axioms nearest_neighbor_crossing
#print axioms nearest_neighbor_equal_distance
end LeanSuite.PPTSlot
