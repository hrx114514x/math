import Suite.RankV10OriginalThreeDMatrix
import Suite.RankV10LiteralMatrixThreeDSubTwo

namespace PPTRank
open scoped InnerProductSpace Matrix ComplexOrder
set_option maxHeartbeats 1600000

/-- Both numbered rank bounds of the literal original matrix theorem,
including the sharp second bound with no intermediate branch callback. -/
theorem original_extreme_ppt_rank_both_bounds
    {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X.PosSemidef) (hP : (partialFirst X).PosSemidef)
    (fullI : ∀ x : I→ℂ,(∀ y : J→ℂ,X.mulVec (fun p=>x p.1*y p.2)=0)→x=0)
    (fullJ : ∀ y : J→ℂ,(∀ x : I→ℂ,X.mulVec (fun p=>x p.1*y p.2)=0)→y=0)
    (extreme : ∀ Y Z,Y+Z=X→Y.PosSemidef→(partialFirst Y).PosSemidef→
      Z.PosSemidef→(partialFirst Z).PosSemidef→∃ r : ℝ,0≤r∧Y=(r:ℂ)•X)
    (hRank : 2≤Module.finrank ℂ (LinearMap.range X.mulVecLin))
    (d : ℕ) (hSurp : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+d) :
    Fintype.card I≤3*d ∧ (2≤d → Fintype.card I≤3*d-2) := by
  exact ⟨extreme_ppt_matrix_first_local_rank_le_three_rank_surplus
    X hX hP fullI fullJ extreme hRank d hSurp,
    fun hd=>extreme_ppt_matrix_first_local_rank_le_three_rank_surplus_sub_two
      X hX hP fullI fullJ extreme d hd hSurp⟩

/-- Original lower-rank corollary. The integer expression is exactly
ceil((a+2)/3). The supplied d is the actual original rank surplus. -/
theorem original_extreme_ppt_rank_ge_second_local_add_ceil
    {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X.PosSemidef) (hP : (partialFirst X).PosSemidef)
    (fullI : ∀ x : I→ℂ,(∀ y : J→ℂ,X.mulVec (fun p=>x p.1*y p.2)=0)→x=0)
    (fullJ : ∀ y : J→ℂ,(∀ x : I→ℂ,X.mulVec (fun p=>x p.1*y p.2)=0)→y=0)
    (extreme : ∀ Y Z,Y+Z=X→Y.PosSemidef→(partialFirst Y).PosSemidef→
      Z.PosSemidef→(partialFirst Z).PosSemidef→∃ r : ℝ,0≤r∧Y=(r:ℂ)•X)
    (hRank : 2≤Module.finrank ℂ (LinearMap.range X.mulVecLin))
    (d : ℕ) (hSurp : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+d)
    (hA : 6≤Fintype.card I) :
    Fintype.card J+(Fintype.card I+4)/3≤Module.finrank ℂ (LinearMap.range X.mulVecLin) := by
  obtain ⟨common,sharp⟩ := original_extreme_ppt_rank_both_bounds X hX hP fullI fullJ extreme hRank d hSurp
  have hs := sharp (show 2≤d by omega)
  omega

end PPTRank

#print axioms PPTRank.original_extreme_ppt_rank_both_bounds
#print axioms PPTRank.original_extreme_ppt_rank_ge_second_local_add_ceil

