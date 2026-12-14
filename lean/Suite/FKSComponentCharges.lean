import Suite.FKSOrdinaryCharges

namespace FKS
open scoped BigOperators
noncomputable section

/-- Per-vertex low-rank contribution to the forest budget. -/
def componentSideFee (i : ℕ) : ℝ := if i ≤ 4 then (i:ℝ)/42 else 0

/-- The saving of at least 2/7 per vertex in a tree before using any
special information about strict/tied vertices. -/
theorem component_rank_fee_bound (i : ℕ) (hi : 2 ≤ i) :
    (1/3+starSurcharge (i:ℝ))+componentSideFee i ≤ 5/7 := by
  by_cases h : i ≤ 4
  · interval_cases i <;> norm_num [componentSideFee,starSurcharge]
  · have h5 : (5:ℝ) ≤ (i:ℝ) := by exact_mod_cast (show 5 ≤ i by omega)
    have H := star_surcharge_anti (by norm_num : (2:ℝ) ≤ 5) h5
    have HH : starSurcharge (i:ℝ) ≤ 4/21 := H.trans (by norm_num [starSurcharge])
    rw [componentSideFee,if_neg h]
    linarith only [HH]

/-- Connect the §8(i) combined coverlist budget and the actual rank
penalties to the large-tree component inequality. Vertices are labelled,
so the two orientations never identify the same edge. -/
theorem component_large_tree_rank_account {F : Type} (verts : Finset F)
    (rank : F → ℕ) (ordinary : F → ℝ) (residual : ℝ) (links : ℕ)
    (hrank : ∀ f ∈ verts, 2 ≤ rank f)
    (hord : ∀ f ∈ verts, ordinary f ≤ 1/3+starSurcharge (rank f:ℝ))
    (hres : residual ≤ ∑ f ∈ verts, componentSideFee (rank f))
    (hbig : 7 ≤ verts.card) (htree : verts.card = links+1) :
    (∑ f ∈ verts, ordinary f)+residual ≤ 2*(links:ℝ)-(verts.card:ℝ) := by
  apply large_component_budget _ _ _ (Or.inr ⟨hbig,htree,?_⟩)
  calc
    _ ≤ ∑ f ∈ verts, (ordinary f+componentSideFee (rank f)) := by
      rw [Finset.sum_add_distrib]
      linarith only [hres]
    _ ≤ ∑ _f ∈ verts, (5:ℝ)/7 := by
      apply Finset.sum_le_sum
      intro f hf
      exact (add_le_add_right (hord f hf) _).trans (component_rank_fee_bound _ (hrank f hf))
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- The ordinary part of the side-of-size-two argument, with the common
neighbor's weight lower bounding the assigned largest blocker weight.
The two opposite losses add to that common neighbor's weight. -/
theorem component_two_vertex_ordinary
    (a b leftPivot rightPivot leftCost rightCost : ℝ)
    (hLp : a+b ≤ leftPivot) (hRp : a+b ≤ rightPivot)
    (hL : leftCost ≤ 2/3) (hR : rightCost ≤ 2/3)
    (hLs : 2*b < leftPivot → leftCost ≤ 0)
    (hRs : 2*a < rightPivot → rightCost ≤ 0)
    (hLt : 2*b ≤ leftPivot → leftCost ≤ 13/28)
    (hRt : 2*a ≤ rightPivot → rightCost ≤ 13/28) :
    leftCost+rightCost ≤ 13/14 := by
  rcases lt_trichotomy a b with H | H | H
  · have K := hRs (show 2*a < rightPivot by linarith only [H,hRp])
    linarith only [hL,K]
  · have K := hLt (show 2*b ≤ leftPivot by linarith only [H,hLp])
    have J := hRt (show 2*a ≤ rightPivot by linarith only [H,hRp])
    linarith only [K,J]
  · have K := hLs (show 2*b < leftPivot by linarith only [H,hLp])
    linarith only [K,hR]

#print axioms component_rank_fee_bound
#print axioms component_large_tree_rank_account
#print axioms component_two_vertex_ordinary
end
end FKS
