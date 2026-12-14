import Suite.RankExternalIsolation
import Suite.RankV10NormalRow

open scoped Matrix InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1400000

/-- Construction of the actual complex-linear matrix family on a
pure-external block. The adjointed primed family follows from the
crossed Gram identity at one normalized old first coordinate, not a
compatibility assumption. The resulting row identities hold on all
second inputs after the explicit off-block isolation input. -/
theorem external_projected_matrices_of_isolated_block
    {A B F F' n : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    [Fintype n] [DecidableEq n]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B →ₗ[ℂ] F')
    (gram : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (u₀ : A)
    (E : EuclideanSpace ℂ n →ₗ[ℂ] B) (P : B →ₗ[ℂ] EuclideanSpace ℂ n)
    (J : EuclideanSpace ℂ n →ₗᵢ[ℂ] F)
    (Jp : EuclideanSpace ℂ n →ₗᵢ[ℂ] F')
    (old : ∀ z, C u₀ (E z) = J z) (oldp : ∀ z, Cp u₀ (E z) = Jp z)
    (off : ∀ h b w, ⟪J w,C h (b - E (P b))⟫_ℂ = 0 ∧
      ⟪Jp w,Cp h (b - E (P b))⟫_ℂ = 0) :
    ∃ M : A →ₗ[ℂ] Matrix n n ℂ, ∀ h b w,
      ⟪J w,C h b⟫_ℂ = ⟪w,Matrix.toEuclideanLin (M h) (P b)⟫_ℂ ∧
      ⟪Jp w,Cp h b⟫_ℂ = ⟪w,Matrix.toEuclideanLin (M h)ᴴ (P b)⟫_ℂ := by
  let L := J.toLinearMap
  let Lp := Jp.toLinearMap
  let D : A →ₗ[ℂ] (EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) := by
    refine
      { toFun := fun h => (LinearMap.adjoint L).comp ((C h).comp E)
        map_add' := ?_
        map_smul' := ?_ }
    · intro x y
      apply LinearMap.ext
      intro b
      simp [LinearMap.comp_apply]
    · intro c x
      apply LinearMap.ext
      intro b
      simp [LinearMap.comp_apply]
  let Dp (h : A) := (LinearMap.adjoint Lp).comp ((Cp h).comp E)
  let M : A →ₗ[ℂ] Matrix n n ℂ := Matrix.toEuclideanLin.symm.toLinearMap.comp D
  have hM (h : A) : Matrix.toEuclideanLin (M h) = D h :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hp (h : A) : Dp h = (D h).adjoint := by
    have hh : D h = (Dp h).adjoint :=
      external_diagonal_adjoint (fun a => C a) Cp gram u₀ h E L Lp old oldp
    rw [hh,LinearMap.adjoint_adjoint]
  refine ⟨M,fun h b w => ?_⟩
  have hb : b = b - E (P b) + E (P b) := by abel
  have ho : ⟪J w,C h b⟫_ℂ = ⟪J w,C h (E (P b))⟫_ℂ := by
    conv_lhs => rw [hb,map_add,inner_add_right,(off h b w).1,zero_add]
  have hop : ⟪Jp w,Cp h b⟫_ℂ = ⟪Jp w,Cp h (E (P b))⟫_ℂ := by
    conv_lhs => rw [hb,map_add,inner_add_right,(off h b w).2,zero_add]
  constructor
  · rw [ho,hM]
    exact (LinearMap.adjoint_inner_right L w (C h (E (P b)))).symm
  · rw [hop]
    calc
      ⟪Jp w,Cp h (E (P b))⟫_ℂ = ⟪w,Dp h (P b)⟫_ℂ :=
        (LinearMap.adjoint_inner_right Lp w (Cp h (E (P b)))).symm
      _ = ⟪w,(D h).adjoint (P b)⟫_ℂ := by rw [hp]
      _ = ⟪D h w,P b⟫_ℂ := LinearMap.adjoint_inner_right (D h) w (P b)
      _ = ⟪w,Matrix.toEuclideanLin (M h)ᴴ (P b)⟫_ℂ := by
        rw [← hM,external_matrix_adjoint_action_inner,Matrix.conjTranspose_conjTranspose]

#print axioms external_projected_matrices_of_isolated_block
end PPTRank
