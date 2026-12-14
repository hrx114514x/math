import Suite.GlueV13ShiftBox
import Suite.GlueV13Swap
import Suite.GlueV12Complete

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
local notation "P₀" => commonProjector

/-- The concrete shift seeds give the original a+b−1 existence family
for every a,b≥5 (here a=m+2, b=n+2). Full complex cone extremality,
nonzero PPT and all four ranks are verified. This does not assert a
rational choice of the gluing coordinate matrices or infinitely many
directions for the output. -/
theorem all_dimensions_shift_gluing (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ R : M PUnit (Fin m) (Fin n) PUnit,
      R.PosSemidef ∧ (aft R).PosSemidef ∧ R ≠ 0 ∧ coneExtreme R ∧
      (marginalL R).rank = m+2 ∧ (marginalR R).rank = n+2 ∧
      R.rank = m+n+3 ∧ (aft R).rank = m+n+3 := by
  let X := shiftBox n
  let T := shiftBox m
  let Y := swapTensor T
  obtain ⟨hX,hXT,ex,rX,rXT,lX,mX,a,b,ha,hb,hprod⟩ := shift_box_data n hn
  obtain ⟨hT,hTT,eT,rT,rTT,lT,mT,u,v,hu,hv,hTprod⟩ := shift_box_data m hm
  have ⟨hY,hYT⟩ := swapTensor_ppt hT hTT
  have eY := swapTensor_extreme eT
  have rY : Y.rank = m+2 := (swapTensor_rank T).trans rT
  have rYT : (localPT Y).rank = m+2 := (swapTensor_pt_rank T).trans rTT
  have hYprod := swapTensor_range_product T u v hTprod
  have rn : 1 < X.rank := by change 1 < (shiftBox n).rank; omega
  have rm : 1 < Y.rank := by omega
  change (shiftBox n).rank = n+2 at rX
  obtain ⟨U,V,_,_,_,_,_,_,d₁,d₂,_,_,ps,pst,ne,ex',br,bt,ld,rd⟩ :=
    glue_arbitrary_products X Y hX hXT ex hY hYT eY rn rm lX mX mT lT a b v u ha hb hv hu hprod hYprod
  change Matrix.rank _ = X.rank+(localPT Y).rank-1 at br
  change Matrix.rank _ = (localPT X).rank+Y.rank-1 at bt
  have ld' : (marginalL ((d₁:ℂ) • U+(d₂:ℂ) • aft V-P₀)).rank = m+2 := by
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ld
  have rd' : (marginalR ((d₁:ℂ) • U+(d₂:ℂ) • aft V-P₀)).rank = n+2 := by
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using rd
  refine ⟨_,ps,pst,ne,ex',ld',rd',?_,?_⟩
  · change Matrix.rank _ = _ at rX
    have rX' : X.rank = n+2 := rX
    omega
  · have rXT' : (localPT X).rank = n+2 := rXT
    omega

#print axioms all_dimensions_shift_gluing
end LeanSuite.GlueV10
