import Suite.MatroidV10SparseOverlapCount
import Suite.MatroidV10SparseClosureSplit
open scoped BigOperators
namespace MatroidBounds
section
variable {E C : Type} [Fintype E] [DecidableEq E] [DecidableEq C]

/-- Original §5 pivot cost: selected members belong to every closure,
so they alone contribute (k−1)x(P) to the measured excess multiplicity. -/
theorem sparse_pivot_overlap_lower
    (colors : Finset C) (hColors : colors.Nonempty) (r : C → Finset E → ℕ)
    (P : Finset E) (x : E → ℝ) (hx : ∀ e,0≤x e) :
    ((colors.card-1:ℕ):ℝ)*rankLoad x P ≤
      (∑ c ∈ colors,rankLoad x (actualRankClosure (r c) P)) -
      rankLoad x (colors.biUnion (fun c => actualRankClosure (r c) P)) := by
  classical
  rw [sparse_rank_closure_overlap_identity colors (fun c => actualRankClosure (r c) P) x]
  rw [show ((colors.card-1:ℕ):ℝ)*rankLoad x P =
    ∑ e ∈ P,((colors.card-1:ℕ):ℝ)*x e by simp [rankLoad,Finset.mul_sum]]
  have hSub : P⊆colors.biUnion (fun c => actualRankClosure (r c) P) := by
    intro e he
    obtain ⟨c,hc⟩ := hColors
    exact Finset.mem_biUnion.mpr ⟨c,hc,subset_actualRankClosure (r c) P he⟩
  have hEq (e : E) (he : e∈P) :
      colors.filter (fun c => e∈actualRankClosure (r c) P) = colors :=
    Finset.filter_true_of_mem (fun c _ => subset_actualRankClosure (r c) P he)
  calc
    _ = ∑ e ∈ P, (((colors.filter (fun c => e∈actualRankClosure (r c) P)).card-1:ℕ):ℝ)*x e :=
      Finset.sum_congr rfl (fun e he => by rw [hEq e he])
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ =>
      mul_nonneg (by positivity) (hx e))

#print axioms sparse_pivot_overlap_lower
end
end MatroidBounds
