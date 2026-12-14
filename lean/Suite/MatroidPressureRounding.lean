import Suite.MatroidBlockRanks
import Suite.MatroidPressureConsequences
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

namespace MatroidPressure
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def colorSet (c : Nat) : Finset Elem :=
  Finset.univ.filter fun e : Elem => c ∈ colors e.val

theorem color_block_small (c : Nat) (r : Row) :
    (colorSet c ∩ fullRow r).card ≤ 1 := by
  let i : Color := ⟨r.val / 129, by have h := r.isLt; omega⟩
  let j : Block := ⟨r.val % 129, Nat.mod_lt _ (by decide)⟩
  have hij : 129 * i.val + j.val = r.val := by dsimp [i,j]; omega
  have toRow (e : Elem) (he : e ∈ fullRow r) : e.val ∈ row i j := by
    unfold fullRow at he
    obtain ⟨b,hb,heb⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have hb' : b ∈ row i j := by simpa only [row, hij] using hb
    have hblt := (row_facts i j).2.1 b hb'
    have hEq := congrArg Fin.val heb
    change b % 769 = e.val at hEq
    rw [Nat.mod_eq_of_lt hblt] at hEq
    simpa only [hEq] using hb'
  apply Finset.card_le_one.mpr
  intro e he f hf
  have he' := Finset.mem_inter.mp he
  have hf' := Finset.mem_inter.mp hf
  by_contra hne
  exact no_block_collision i j e.val f.val c (toRow e he'.2) (toRow f hf'.2)
    (fun hv => hne (Fin.ext hv))
    ((Finset.mem_filter.mp he'.1).2) ((Finset.mem_filter.mp hf'.1).2)

theorem color_labeled_count (e : Elem) :
    ((Finset.range 293).filter fun c => e ∈ colorSet c).card = demand e.val := by
  have he := element_colors e
  have hset : ((Finset.range 293).filter fun c => e ∈ colorSet c) = (colors e.val).toFinset := by
    ext c
    simp only [colorSet, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and,
      List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨of_decide_eq_true (List.all_eq_true.mp he.2.2 _ h), h⟩⟩
  rw [hset, List.toFinset_card_of_nodup he.2.1, he.1]

/-- The greedily colored sets satisfy the stronger rank-one-block system.
    Their exact uniform law gives a genuine small-dilation certificate, and no
    feasible linear price can expose this point at a value above 293/126. -/
theorem exact_price_upper (q : Elem → ℚ)
    (hq : ∀ t : Finset Elem, (∀ r : Row, (t ∩ fullRow r).card ≤ 1) → ∑ e ∈ t, q e ≤ 1) :
    (∑ e : Elem, q e * x e) ≤ 293/126 := by
  let C := Finset.range 293
  have hcard : C.card = 293 := Finset.card_range 293
  have h : (∑ c ∈ C, ∑ e ∈ colorSet c, q e) ≤ 293 := calc
    _ ≤ ∑ _ ∈ C, (1 : ℚ) := by
      apply Finset.sum_le_sum
      intro c _
      exact hq (colorSet c) (color_block_small c)
    _ = _ := by simp [hcard]
  have eq : (∑ c ∈ C, ∑ e ∈ colorSet c, q e) = 126 * (∑ e : Elem, q e * x e) := by
    simp only [colorSet, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have eq' : (∑ c ∈ C, if c ∈ colors e.val then q e else 0) =
        ∑ c ∈ (C.filter fun c => e ∈ colorSet c), q e := by
      rw [Finset.sum_filter]
      simp only [colorSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [eq']
    simp only [Finset.sum_const, nsmul_eq_mul, C, color_labeled_count, x]
    ring
  rw [eq] at h
  apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 126)).mpr
  simpa only [mul_comm] using h

#print axioms exact_price_upper
end MatroidPressure
