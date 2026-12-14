import Suite.MatroidTraceExtremality

namespace MatroidBounds
open scoped BigOperators
set_option maxHeartbeats 0
variable {E R : Type} [Fintype E] [Fintype R] [DecidableEq E]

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

/-- A kernel direction supported where x is strictly positive is zero
    at an extreme point, even with zero or integral coordinates elsewhere. -/
theorem active_rank_rows_zero_kernel (row : R → Finset E) (bound : R → ℝ) (x : E → ℝ)
    (hx : RankFeasible row bound x)
    (hext : ∀ y z, RankFeasible row bound y → RankFeasible row bound z →
      (∀ e, x e = (y e+z e)/2) → y = x ∧ z = x)
    (v : E → ℝ)
    (hSupp : ∀ e, v e≠0 → 0<x e)
    (hkernel : ∀ i, rankLoad x (row i)=bound i → rankLoad v (row i)=0) :
    v=0 := by
  classical
  let support := (Finset.univ : Finset E).filter (fun e => v e≠0)
  obtain ⟨d₁,hd₁,hd₁'⟩ := lower_bound_pos support
    (fun e => x e/(1+|v e|)) (fun e hi => div_pos (hSupp e (Finset.mem_filter.mp hi).2)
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
      by_cases hs : v e=0
      · simpa [y,hs] using hx.1 e
      have hmem : e∈support := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
      have hh := hsmall _ _ ((min_le_left d₁ d₂).trans (hd₁' e hmem))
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
      by_cases hs : v e=0
      · simpa [z,hs] using hx.1 e
      have hmem : e∈support := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
      have hh := hsmall _ _ ((min_le_left d₁ d₂).trans (hd₁' e hmem))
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
  change x e + δ*v e = x e at h
  have hm : δ*v e = 0 := by linarith only [h]
  exact (mul_eq_zero.mp hm).resolve_left hδ.ne'

#print axioms active_rank_rows_zero_kernel
end MatroidBounds
