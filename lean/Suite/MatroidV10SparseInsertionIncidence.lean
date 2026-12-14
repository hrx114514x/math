import Suite.MatroidV10SparseInsertionBudget
open scoped BigOperators
namespace MatroidBounds
section
variable {E I : Type} [DecidableEq E] [DecidableEq I]

/-- At most two prescribed labels cost at most 2h exceptional incidences,
even when they occupy the same summand. -/
theorem sparse_insertion_exception_count
    (T : Finset I) (L : Finset E) (dom : I → Finset E) (h : ℝ)
    (hh : 0≤h) (hTwo : L.card≤2)
    (hDegree : ∀ e∈L, ((T.filter (fun i => e∈dom i)).card:ℝ)≤h) :
    (∑ i ∈ T, ((L∩dom i).card:ℝ)) ≤ 2*h := by
  classical
  have hSwap : (∑ i ∈ T, ((L∩dom i).card:ℝ)) =
      ∑ e ∈ L, ((T.filter (fun i => e∈dom i)).card:ℝ) := by
    have hCast (i : I) : ((L∩dom i).card:ℝ) =
        ∑ e ∈ L, if e∈dom i then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter]
    have hCast' (e : E) :
        ((T.filter (fun i => e∈dom i)).card:ℝ) =
        ∑ i ∈ T, if e∈dom i then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    simp_rw [hCast,hCast']
    exact Finset.sum_comm
  have hTwo' : (L.card:ℝ)≤2 := by exact_mod_cast hTwo
  calc
    _ = ∑ e ∈ L, ((T.filter (fun i => e∈dom i)).card:ℝ) := hSwap
    _ ≤ ∑ _e ∈ L, h := Finset.sum_le_sum hDegree
    _ = (L.card:ℝ)*h := by simp
    _ ≤ 2*h := mul_le_mul_of_nonneg_right hTwo' hh

#print axioms sparse_insertion_exception_count
end
end MatroidBounds
