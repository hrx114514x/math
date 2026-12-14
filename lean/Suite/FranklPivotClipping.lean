import Suite.FranklThreshold

namespace FranklThreshold

open Finset
open scoped Classical

/-- Shortening an axis and clipping the threshold to the new maximum
can only increase the normalized uniform passing fraction. -/
theorem clipped_fraction {x m n : ℝ} (hx : 0 ≤ x) (hxm : x ≤ m)
    (hn : 0 < n) (hnm : n ≤ m) : x/m ≤ min x n/n := by
  have hm : 0 < m := hn.trans_le hnm
  rcases le_total x n with h | h
  · rw [min_eq_left h]
    exact div_le_div_of_nonneg_left hx hn hnm
  · rw [min_eq_right h, div_self hn.ne']
    exact (div_le_one hm).mpr hxm

/-- Under actual removal of ranges in §3, every surviving witness gets
at least its previous conditional visibility on the nonpivot heads. -/
theorem visibility_clipping {V : Type*} [Fintype V] [DecidableEq V]
    (m n e : V → ℕ) (hn : ∀ i, 1 ≤ n i) (hnm : n ≤ m)
    (hE : e ≤ m) (i : V) :
    visibility m i e ≤ visibility n i (fun j => min (e j) (n j)) := by
  unfold visibility
  apply Finset.prod_le_prod
  · intro j hj
    positivity
  · intro j hj
    rw [Nat.cast_min]
    exact clipped_fraction (by positivity) (by exact_mod_cast hE j)
      (by exact_mod_cast (show 0 < n j by have := hn j; omega)) (by exact_mod_cast hnm j)

end FranklThreshold

#print axioms FranklThreshold.visibility_clipping
