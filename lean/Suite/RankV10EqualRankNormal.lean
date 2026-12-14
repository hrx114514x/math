import Suite.RankV10ProjectedMatrices
import Suite.RankV10OperatorQuadratic

open scoped Matrix InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 2100000

/-- In the equality-rank case, a normalized old slice already exhausts
the original Gram space. The true crossed identity forces the
whole projected family to be normal and the primed residual to vanish.
Explicit isometric coordinates are the only normalization premise. -/
theorem equality_rank_normal_family_and_no_primed_residual
    {A B F F' n : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    [Fintype n] [DecidableEq n]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B →ₗ[ℂ] F')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (h₀ : A) (E : EuclideanSpace ℂ n ≃ₗ[ℂ] B)
    (J : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] F)
    (Jp : EuclideanSpace ℂ n →ₗᵢ[ℂ] F')
    (old : ∀ v, C h₀ (E v) = J v)
    (oldp : ∀ v, Cp h₀ (E v) = Jp v) :
    ∃ M : A →ₗ[ℂ] Matrix n n ℂ,
      (∀ h, (M h)ᴴ * M h = M h * (M h)ᴴ) ∧
      (∀ h v, C h (E v) = J (Matrix.toEuclideanLin (M h) v) ∧
        Cp h (E v) = Jp (Matrix.toEuclideanLin (M h)ᴴ v)) := by
  classical
  have off (h : A) (b : B) (w : EuclideanSpace ℂ n) :
      ⟪J w,C h (b - E (E.symm b))⟫_ℂ = 0 ∧
      ⟪Jp w,Cp h (b - E (E.symm b))⟫_ℂ = 0 := by
    rw [E.apply_symm_apply,sub_self,map_zero,map_zero,inner_zero_right,inner_zero_right]
    exact ⟨rfl,rfl⟩
  obtain ⟨M,rows⟩ := external_projected_matrices_of_isolated_block C Cp g h₀
    E.toLinearMap E.symm.toLinearMap J.toLinearIsometry Jp old oldp off
  let D (h : A) := Matrix.toEuclideanLin (M h)
  let Dp (h : A) := Matrix.toEuclideanLin (M h)ᴴ
  have rr (h : A) (v w : EuclideanSpace ℂ n) :
      ⟪J w,C h (E v)⟫_ℂ = ⟪w,D h v⟫_ℂ ∧
      ⟪Jp w,Cp h (E v)⟫_ℂ = ⟪w,Dp h v⟫_ℂ := by
    simpa [D,Dp] using rows h (E v) w
  have orig (h : A) (v : EuclideanSpace ℂ n) : C h (E v) = J (D h v) := by
    apply ext_inner_left ℂ
    intro y
    obtain ⟨w,rfl⟩ := J.surjective y
    rw [J.inner_map_map,(rr h v w).1]
  let tail (h : A) (v : EuclideanSpace ℂ n) := Cp h (E v) - Jp (Dp h v)
  have orth (h : A) (v w : EuclideanSpace ℂ n) :
      ⟪Jp w,tail h v⟫_ℂ = 0 := by
    rw [show tail h v = Cp h (E v) - Jp (Dp h v) by rfl,
      inner_sub_right,(rr h v w).2,Jp.inner_map_map,sub_self]
  have hn (h : A) (v : EuclideanSpace ℂ n) :
      ‖D h v‖^2 = ‖Dp h v‖^2 + ‖tail h v‖^2 := by
    have ht : Jp (Dp h v) + tail h v = Cp h (E v) := by dsimp [tail]; abel
    have he : ‖Cp h (E v)‖^2 = ‖Jp (Dp h v)‖^2 + ‖tail h v‖^2 := by
      simpa only [pow_two,ht] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orth h v (Dp h v))
    have hb := g h h (E v) (E v)
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hb
    have hh : ‖Cp h (E v)‖^2 = ‖C h (E v)‖^2 := by exact_mod_cast hb
    rw [orig,J.norm_map] at hh
    rw [Jp.norm_map] at he
    exact hh.symm.trans he
  have hNormal (h : A) : (M h)ᴴ * M h = M h * (M h)ᴴ := by
    apply normal_of_nonnegative_projected_norm_difference
    intro v
    change 0 ≤ ‖D h v‖^2 - ‖Dp h v‖^2
    linarith [hn h v,sq_nonneg ‖tail h v‖]
  refine ⟨M,hNormal,fun h v => ⟨orig h v,?_⟩⟩
  have hdif := projected_adjoint_norm_diff_eq_commutator (M h) v
  rw [hNormal h,sub_self,Matrix.zero_mulVec,dotProduct_zero,Complex.zero_re] at hdif
  change ‖D h v‖^2 - ‖Dp h v‖^2 = 0 at hdif
  have hz : ‖tail h v‖^2 = 0 := by linarith [hn h v]
  have ht : tail h v = 0 := norm_eq_zero.mp (pow_eq_zero hz)
  exact sub_eq_zero.mp ht

#print axioms equality_rank_normal_family_and_no_primed_residual
end PPTRank
