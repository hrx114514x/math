import Suite.MatroidPressure
import Mathlib.Tactic.Ring

namespace MatroidPressure
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- Consequence of the exact margin: no nonzero nonnegative common test vector
    can satisfy both necessary scalar inequalities in pressure.md §3.
    The aggregate basis-cone inequality is an explicit hypothesis. -/
theorem no_simultaneous_test (alpha : Elem → ℚ)
    (ha : ∀ e, 0 ≤ alpha e) (hne : ∃ e, 0 < alpha e)
    (hbase : (∑ e : Elem, alpha e * (p e - 6)) ≤ 0)
    (htest : (∑ e : Elem, alpha e * (1 - 5*x e)) ≤ 0) :
    False := by
  let z : Elem → ℚ := fun e => alpha e * (p e - 5*x e - 5)
  have hlocal (e : Elem) : 0 < p e - 5*x e - 5 := by linarith [surplus e]
  have hz : 0 < ∑ e : Elem, z e := by
    obtain ⟨e,he⟩ := hne
    exact Finset.sum_pos' (fun f _ => mul_nonneg (ha f) (hlocal f).le)
      ⟨e, Finset.mem_univ e, mul_pos he (hlocal e)⟩
  have hsum :
      (∑ e : Elem, z e) =
      (∑ e : Elem, alpha e * (p e - 6)) +
      (∑ e : Elem, alpha e * (1 - 5*x e)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    dsimp [z]
    ring
  linarith

/-- Every color class meets each of the input blocks in at most one element.
    Thus the provided coloring is a certificate even with all blocks set to rank one. -/
theorem no_block_collision (i : Color) (j : Block) (e f c : Nat)
    (he : e ∈ row i j) (hf : f ∈ row i j) (hne : e ≠ f)
    (hce : c ∈ colors e) (hcf : c ∈ colors f) : False := by
  have h := (List.nodup_flatMap.mp (block_colors_disjoint i j)).2
  have hd : (colors e).Disjoint (colors f) :=
    List.Pairwise.forall (fun _ _ h => h.symm) h he hf hne
  exact hd hce hcf

/-- Sampling uniformly among the 293 checked colors gives the claimed per-element
    marginal, and every color class obeys the stronger rank-one-block system. -/
theorem exact_coloring_certificate (e : Elem) :
    ((colors e.val).length : ℚ) / 293 = (126/293 : ℚ) * x e := by
  rw [(element_colors e).1]
  unfold x
  ring

#print axioms no_simultaneous_test
#print axioms exact_coloring_certificate
end MatroidPressure
