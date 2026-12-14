import Suite.MatroidTightTrace
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

namespace MatroidBounds
open scoped BigOperators
set_option maxHeartbeats 0
variable {E R D : Type} [Fintype E] [Fintype R] [DecidableEq E]

private theorem lower_bound_pos {I : Type} (s : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ d : ℝ, 0 < d ∧ ∀ i ∈ s, d ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun i hi => (Finset.not_mem_empty i hi).elim⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd,hd'⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min d (f a), lt_min hd (hf a (Finset.mem_insert_self _ _)), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hd' i hi)

def RankFeasible (row : R → Finset E) (bound : R → ℝ) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ i, rankLoad x (row i) ≤ bound i

/-- At a strictly positive extreme point, active rank rows really have
    full column rank: a nonzero common kernel direction would give a
    legal small two-sided perturbation. No rank-density premise is passed. -/
theorem active_trace_injective (row : R → Finset E) (bound : R → ℝ) (x : E → ℝ)
    (hx : RankFeasible row bound x) (hpos : ∀ e, 0 < x e)
    (hext : ∀ y z, RankFeasible row bound y → RankFeasible row bound z →
      (∀ e, x e = (y e+z e)/2) → y = x ∧ z = x) :
    Function.Injective (fun f : E → ℝ => fun i : {i : R // rankLoad x (row i) = bound i} =>
      rankLoad f (row i)) := by
  classical
  intro f g hfg
  let v e := f e - g e
  have hkernel (i : R) (hi : rankLoad x (row i) = bound i) :
      rankLoad v (row i) = 0 := by
    have h : rankLoad f (row i) = rankLoad g (row i) := congrFun hfg ⟨i,hi⟩
    simp only [rankLoad, v, Finset.sum_sub_distrib] at h ⊢
    rw [h,sub_self]
  obtain ⟨d₁,hd₁,hd₁'⟩ := lower_bound_pos (Finset.univ : Finset E)
    (fun e => x e/(1+|v e|)) (fun e _ => div_pos (hpos e)
      (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)))
  let loose : Finset R := Finset.univ.filter fun i => rankLoad x (row i) ≠ bound i
  obtain ⟨d₂,hd₂,hd₂'⟩ := lower_bound_pos loose
    (fun i => (bound i - rankLoad x (row i))/(1+|rankLoad v (row i)|)) (by
      intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hx.2 i) hh))
        (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)))
  let δ := min d₁ d₂
  have hδ : 0 < δ := lt_min hd₁ hd₂
  have hsmall (z b : ℝ) (h : δ ≤ b/(1+|z|)) : δ*|z| ≤ b := by
    have h' := (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg z))).mp h
    nlinarith only [h',hδ]
  let y e := x e + δ*v e
  let z e := x e - δ*v e
  have hyzload (i : R) :
      rankLoad y (row i) = rankLoad x (row i) + δ*rankLoad v (row i) ∧
      rankLoad z (row i) = rankLoad x (row i) - δ*rankLoad v (row i) := by
    simp only [rankLoad,y,z,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum, and_self]
  have hrestrict (i : R) : δ*|rankLoad v (row i)| ≤ bound i - rankLoad x (row i) := by
    by_cases h : rankLoad x (row i) = bound i
    · rw [hkernel i h,h,abs_zero,mul_zero,sub_self]
    · have hi : i ∈ loose := Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩
      exact hsmall _ _ ((min_le_right d₁ d₂).trans (hd₂' i hi))
  have hy : RankFeasible row bound y := by
    constructor
    · intro e
      have hh := hsmall _ _ ((min_le_left d₁ d₂).trans (hd₁' e (Finset.mem_univ e)))
      have ht := mul_le_mul_of_nonneg_left (neg_le_abs (v e)) hδ.le
      dsimp [y]
      linarith only [hh,ht]
    · intro i
      rw [(hyzload i).1]
      have hh := hrestrict i
      have ht := mul_le_mul_of_nonneg_left (le_abs_self (rankLoad v (row i))) hδ.le
      linarith only [hh,ht]
  have hz : RankFeasible row bound z := by
    constructor
    · intro e
      have hh := hsmall _ _ ((min_le_left d₁ d₂).trans (hd₁' e (Finset.mem_univ e)))
      have ht := mul_le_mul_of_nonneg_left (le_abs_self (v e)) hδ.le
      dsimp [z]
      linarith only [hh,ht]
    · intro i
      rw [(hyzload i).2]
      have hh := hrestrict i
      have ht := mul_le_mul_of_nonneg_left (neg_le_abs (rankLoad v (row i))) hδ.le
      linarith only [hh,ht]
  have he := (hext y z hy hz (fun e => by dsimp [y,z]; ring)).1
  funext e
  have h := congrFun he e
  change x e + δ*(f e-g e) = x e at h
  have hm : δ*(f e-g e) = 0 := by linarith only [h]
  rcases mul_eq_zero.mp hm with hn|hv
  · exact (hδ.ne' hn).elim
  · exact sub_eq_zero.mp hv

variable [Fintype D]

/-- The rank-density inequality now follows from actual extremality and
    whole-block tight-row reconstruction, without assuming active rank. -/
theorem extremal_trace_count (row : R → Finset E) (bound : R → ℝ) (x : E → ℝ)
    (hx : RankFeasible row bound x) (hpos : ∀ e, 0 < x e)
    (hext : ∀ y z, RankFeasible row bound y → RankFeasible row bound z →
      (∀ e, x e = (y e+z e)/2) → y = x ∧ z = x)
    (block : D → Finset E)
    (hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset D) : Set D) block)
    (htrace : ∀ i, rankLoad x (row i) = bound i → ∃ I : Finset D, row i = I.biUnion block) :
    Fintype.card E ≤ Fintype.card D := by
  exact trace_count block (fun t : {i : R // rankLoad x (row i) = bound i} => row t.val)
    hdis (fun t => htrace t.val t.property) (active_trace_injective row bound x hx hpos hext)

/-- Only the selected trace must be disjoint; blocks of distinct matroid
    colors may overlap, as they do in an actual common rank polytope. -/
theorem extremal_trace_count_row_local (row : R → Finset E) (bound : R → ℝ) (x : E → ℝ)
    (hx : RankFeasible row bound x) (hpos : ∀ e, 0 < x e)
    (hext : ∀ y z, RankFeasible row bound y → RankFeasible row bound z →
      (∀ e, x e = (y e+z e)/2) → y = x ∧ z = x)
    (block : D → Finset E)
    (htrace : ∀ i, rankLoad x (row i) = bound i → ∃ I : Finset D,
      row i = I.biUnion block ∧ Set.PairwiseDisjoint (↑I : Set D) block) :
    Fintype.card E ≤ Fintype.card D := by
  exact trace_count_row_local block (fun t : {i : R // rankLoad x (row i) = bound i} => row t.val)
    (fun t => htrace t.val t.property) (active_trace_injective row bound x hx hpos hext)

#print axioms extremal_trace_count_row_local
#print axioms active_trace_injective
#print axioms extremal_trace_count
end MatroidBounds
