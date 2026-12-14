import Suite.GlueV14ShiftDirections
import Suite.GlueV14GlueInfinite
import Suite.GlueV13RatShift
import Suite.GlueV13Entangled

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

theorem shiftBox_pt_symmetric (n : ℕ) (hn : 3 ≤ n) :
    (localPT (shiftBox n))ᵀ = localPT (shiftBox n) := by
  have h := (shift_box_data n hn).2.1.isHermitian
  let S : Matrix (Option PUnit × Option (Fin n)) (Option PUnit × Option (Fin n)) ℚ :=
    fun x y => rationalShiftBox n (y.1,x.2) (x.1,y.2)
  have e : S.map (Rat.castHom ℂ) = localPT (shiftBox n) := by
    rw [← rational_cast_shift_box]
    rfl
  rw [← e]
  change Sᵀ.map (Rat.castHom ℂ) = _
  rw [rational_cast_transpose,e]
  exact h

/-- The constructed shift family in all dimensions a,b≥5 has
infinitely many distinct product lines in both ranges. The same
output is nonseparable, full complex extreme, and has all four
claimed ranks. -/
theorem all_dimensions_infinite_gluing (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ R : M PUnit (Fin m) (Fin n) PUnit,
      R.PosSemidef ∧ (aft R).PosSemidef ∧ R ≠ 0 ∧ coneExtreme R ∧
      (marginalL R).rank = m+2 ∧ (marginalR R).rank = n+2 ∧
      R.rank = m+n+3 ∧ (aft R).rank = m+n+3 ∧
      (tensorDirections R).Infinite ∧ (tensorDirections (aft R)).Infinite ∧
      (¬ ∃ (k : ℕ) (u : Fin k → Part PUnit (Fin m) → ℂ) (v : Fin k → Part (Fin n) PUnit → ℂ),
        R = ∑ j, projector (prodv (u j) (v j))) := by
  let X := shiftBox n
  let T := shiftBox m
  let Y := swapTensor T
  obtain ⟨hX,hXT,eX,rX,rXT,lX,mX,a,b,ha,hb,hprod⟩ := shift_box_data n hn
  obtain ⟨hT,hTT,eT,rT,rTT,lT,mT,u,v,hu,hv,hTprod⟩ := shift_box_data m hm
  have ⟨hY,hYT⟩ := swapTensor_ppt hT hTT
  have eY := swapTensor_extreme eT
  have rY : Y.rank = m+2 := (swapTensor_rank T).trans rT
  have rYT : (localPT Y).rank = m+2 := (swapTensor_pt_rank T).trans rTT
  have hYprod := swapTensor_range_product T u v hTprod
  have rn : 1 < X.rank := by change 1 < (shiftBox n).rank; omega
  have rm : 1 < Y.rank := by omega
  have iX : (tensorDirections (localPT X)).Infinite := (shiftBox_infinite_directions n hn).2
  have iY : (tensorDirections (localPT Y)).Infinite := by
    dsimp only [Y,T]
    rw [swapTensor_pt,shiftBox_pt_symmetric m hm]
    exact swapTensor_infinite_directions (shiftBox_infinite_directions m hm).2
  obtain ⟨R,ps,pst,ne,ex,br,bt,ld,rd,id1,id2⟩ := glue_arbitrary_products_infinite
    X Y hX hXT eX hY hYT eY rn rm lX mX mT lT iX iY a b v u ha hb hv hu hprod hYprod
  have b₁ : R.rank = m+n+3 := by have hr : X.rank = n+2 := rX; omega
  have b₂ : (aft R).rank = m+n+3 := by have hr : (localPT X).rank = n+2 := rXT; omega
  refine ⟨R,ps,pst,ne,ex,?_,?_,b₁,b₂,id1,id2,extreme_rank_above_one_entangled ex (by omega)⟩
  · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ld
  · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using rd

#print axioms all_dimensions_infinite_gluing
end LeanSuite.GlueV10
