import Suite.RankGram
import Mathlib.Analysis.InnerProductSpace.Projection

namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

private theorem actual_inner_projection_pairing_right
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (x y : E) (hx : x∈S) :
    ⟪x,(S.orthogonalProjection y:E)⟫_ℂ=⟪x,y⟫_ℂ := by
  have H := (Submodule.mem_orthogonal S _).mp (Submodule.sub_orthogonalProjection_mem_orthogonal y) x hx
  change ⟪x,y-(S.orthogonalProjection y:E)⟫_ℂ=0 at H
  rw [inner_sub_right,sub_eq_zero] at H
  exact H.symm

private theorem actual_inner_projection_pairing_left
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (x y : E) (hy : y∈S) :
    ⟪(S.orthogonalProjection x:E),y⟫_ℂ=⟪x,y⟫_ℂ := by
  calc
    _ = (starRingEnd ℂ) ⟪y,(S.orthogonalProjection x:E)⟫_ℂ :=
      (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪y,x⟫_ℂ :=
      congrArg (starRingEnd ℂ) (actual_inner_projection_pairing_right S y x hy)
    _ = _ := inner_conj_symm _ _

/-- The mixed equations used by the true inner PPT completion are
exactly the original crossed equations after projecting away
orthogonal components. Both old columns are actual displayed ones. -/
theorem original_cross_gram_supplies_actual_inner_mixed_projection
    {A B E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→B→E) (Cp : A→B→E') (g : CrossGram C Cp)
    (S : Submodule ℂ E) (Sp : Submodule ℂ E')
    (u h : A) (b d : B) (cu : C u d∈S) (cpu : Cp u b∈Sp) :
    ⟪Cp u b,(Sp.orthogonalProjection (Cp h d):E')⟫_ℂ =
      ⟪(S.orthogonalProjection (C h b):E),C u d⟫_ℂ := by
  rw [actual_inner_projection_pairing_right _ _ _ cpu,
      actual_inner_projection_pairing_left _ _ _ cu]
  exact g u h b d

end PPTRank

#print axioms PPTRank.original_cross_gram_supplies_actual_inner_mixed_projection
