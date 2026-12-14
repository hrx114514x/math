import Suite.RankV10OneDimensionalOrthogonalResidual
import Suite.RankV10OneResidualAcrossOrthogonalBlocks
import Suite.RankGram

namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 1600000

/-- From the actual crossed diagonal and a true one-dimensional
unprimed remainder, derive the exact nonnegative form used in
the normal-block argument. -/
theorem true_one_residual_diagonal_from_crossgram
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (h : A) (S : Submodule ℂ E) (Sp : Submodule ℂ E')
    (dim : Module.finrank ℂ S+1=Module.finrank ℂ E) :
    let D := S.orthogonalProjection.toLinearMap.comp (C h)
    let Dp := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
    ∃ w : E,∃ r : B→ₗ[ℂ] ℂ,w∈Sᗮ ∧ ⟪w,w⟫_ℂ=1 ∧
      (∀ b,C h b=(D b:E)+r b•w) ∧
      (∀ b,0≤signedBlockNorm D Dp b+‖r b‖^2) := by
  let D := S.orthogonalProjection.toLinearMap.comp (C h)
  let Dp := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
  obtain ⟨w,r,hW,hunit,_,dec⟩ := one_dimensional_orthogonal_residual_coordinate S dim
  let rb := r.comp (C h)
  have decB (b : B) : C h b=(D b:E)+rb b•w := dec (C h b)
  refine ⟨w,rb,hW,hunit,decB,?_⟩
  intro b
  have e : (Sᗮ.orthogonalProjection (C h b):E)=rb b•w := by
    have H := S.orthogonalProjection_add_orthogonalProjection_orthogonal (C h b)
    exact add_left_cancel (H.trans (decB b))
  have hw : ‖w‖=1 := by
    have H : ‖w‖^2=(1:ℝ) := by rw [norm_sq_eq_re_inner (𝕜:=ℂ),hunit,RCLike.one_re]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using H)
  have nR : ‖Sᗮ.orthogonalProjection (C h b)‖^2=‖rb b‖^2 := by
    change ‖(Sᗮ.orthogonalProjection (C h b):E)‖^2=_
    rw [e,norm_smul,hw,mul_one]
  have hG : ‖Cp h b‖^2=‖C h b‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ),g]
  have E1 := S.norm_sq_eq_add_norm_sq_projection (C h b)
  have E2 := Sp.norm_sq_eq_add_norm_sq_projection (Cp h b)
  rw [nR] at E1
  change 0≤‖S.orthogonalProjection (C h b)‖^2-‖Sp.orthogonalProjection (Cp h b)‖^2+‖rb b‖^2
  linarith only [hG,E1,E2,sq_nonneg ‖Spᗮ.orthogonalProjection (Cp h b)‖]

end PPTRank

#print axioms PPTRank.true_one_residual_diagonal_from_crossgram
