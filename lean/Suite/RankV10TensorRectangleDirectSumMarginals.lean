import Suite.RankV10TilesMarginalFull
namespace PPTRank
open scoped Matrix BigOperators Classical ComplexOrder
namespace TilesEdge
set_option maxHeartbeats 4400000
theorem uniform_block_diagonal_matrix_injective {K V : Type*} [Fintype K] [Fintype V] [DecidableEq K] (D : K→Matrix V V ℂ)
    (Y : Matrix (K×V) (K×V) ℂ)
    (H : ∀ i j p q,Y (i,p) (j,q)=if i=j then D i p q else 0)
    (hD : ∀ i,Function.Injective (D i).mulVecLin) : Function.Injective Y.mulVecLin := by
  classical
  intro x y eq
  funext z
  rcases z with ⟨i,p⟩
  have hh (w : K×V→ℂ) (r : V) : (Y *ᵥ w) (i,r)=(D i *ᵥ fun s => w (i,s)) r := by
    change (∑ s : K×V,Y (i,r) s*w s)=_
    rw [Fintype.sum_prod_type]
    simp_rw [H]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.mulVec,dotProduct]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hE : (D i).mulVecLin (fun s => x (i,s))=(D i).mulVecLin (fun s => y (i,s)) := by
    funext q
    exact (hh x q).symm.trans ((congrFun eq (i,q)).trans (hh y q))
  exact congrFun (hD i hE) p

/-- The actual nonzero rectangles in the direct sum preserve both
local marginal ranks, not just the joint Gram rank. -/
theorem tensor_rectangle_direct_sum_marginals_injective
    {K A B : Type*} [Fintype K] [Fintype A] [Fintype B] [DecidableEq K]
    (X : K→Matrix (A×B) (A×B) ℂ)
    (hf : ∀ k,Function.Injective (firstMarginal (X k)).mulVecLin)
    (hs : ∀ k,Function.Injective (secondMarginal (X k)).mulVecLin) :
    Function.Injective (firstMarginal (tensorRectangleDirectSum X)).mulVecLin ∧
      Function.Injective (secondMarginal (tensorRectangleDirectSum X)).mulVecLin := by
  classical
  have Hf (i j : K) (p q : A) :
    firstMarginal (tensorRectangleDirectSum X) (i,p) (j,q)
      = if i=j then firstMarginal (X i) p q else 0 := by
    unfold firstMarginal
    rw [Fintype.sum_prod_type]
    by_cases h : i=j
    · subst j
      simp only [if_pos rfl]
      rw [Finset.sum_eq_single i]
      · simp [tensorRectangleDirectSum]
      · intro k _ hk
        simp [tensorRectangleDirectSum,Ne.symm hk]
      · simp
    · simp [tensorRectangleDirectSum,h]
  have Hs (i j : K) (p q : B) :
    secondMarginal (tensorRectangleDirectSum X) (i,p) (j,q)
      = if i=j then secondMarginal (X i) p q else 0 := by
    unfold secondMarginal
    rw [Fintype.sum_prod_type]
    by_cases h : i=j
    · subst j
      simp only [if_pos rfl]
      rw [Finset.sum_eq_single i]
      · simp [tensorRectangleDirectSum]
      · intro k _ hk
        simp [tensorRectangleDirectSum,hk]
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro t _
      have H : ¬(k=i ∧ k=k ∧ k=j) := fun G => h (G.1.symm.trans G.2.2)
      exact if_neg H
  constructor
  · exact uniform_block_diagonal_matrix_injective (V:=A) (fun k => firstMarginal (X k)) (firstMarginal (tensorRectangleDirectSum X)) Hf hf
  · exact uniform_block_diagonal_matrix_injective (V:=B) (fun k => secondMarginal (X k)) (secondMarginal (tensorRectangleDirectSum X)) Hs hs
#print axioms tensor_rectangle_direct_sum_marginals_injective
end TilesEdge
end PPTRank

