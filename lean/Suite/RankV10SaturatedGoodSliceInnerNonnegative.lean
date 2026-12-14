import Suite.RankV10SaturatedBothActualResiduals

namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
set_option maxHeartbeats 5000000

theorem actual_saturated_nonnegative_inner_form_at_every_good_slice
    {A B E E' ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (h : A) (hinj : Function.Injective (fun b : zeroFiber C U => C h b)) (v : ι → B)
    (sat : Fintype.card ι+surplus C U=d) (z : B) :
    let S := gramSpan C U ⊤
    let Sp := primedOldSpan (fun a b => Cp a b) U
    let D := S.orthogonalProjection.toLinearMap.comp (C h)
    let Dp := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
    (∀ i, ‖D (v i)‖^2-‖Dp (v i)‖^2<0) →
    (∀ i j, i≠j → ⟪D (v i),D (v j)⟫_ℂ=0 ∧ ⟪Dp (v i),Dp (v j)⟫_ℂ=0) →
    (∀ i, ⟪D (v i),D z⟫_ℂ=0 ∧ ⟪Dp (v i),Dp z⟫_ℂ=0) →
    0≤‖D z‖^2-‖Dp z‖^2 := by
  classical
  let V := zeroFiber C U
  let S := gramSpan C U ⊤
  let Sp := primedOldSpan (fun a b => Cp a b) U
  let D := S.orthogonalProjection.toLinearMap.comp (C h)
  let Dp := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
  change (∀ i, ‖D (v i)‖^2-‖Dp (v i)‖^2<0) →
    (∀ i j,i≠j→⟪D (v i),D (v j)⟫_ℂ=0 ∧ ⟪Dp (v i),Dp (v j)⟫_ℂ=0) →
    (∀ i,⟪D (v i),D z⟫_ℂ=0 ∧ ⟪Dp (v i),Dp z⟫_ℂ=0) →
    0≤‖D z‖^2-‖Dp z‖^2
  intro neg orth extOrth
  by_contra! hNeg
  obtain ⟨shift,R,hR,hDim⟩ := actual_rank_residual_shift_at_old_zero_fiber_injective C _ g U h hinj d dimE
  let moved : B →ₗ[ℂ] B := LinearMap.id - V.subtype.comp shift
  let output : B →ₗ[ℂ] Sᗮ := Sᗮ.orthogonalProjection.toLinearMap.comp ((C h).comp moved)
  let N : B →ₗ[ℂ] R := LinearMap.codRestrict R output hR
  let q (b : B) := ‖D b‖^2-‖Dp b‖^2
  have hS (v : V) : D v=0 :=
    Submodule.orthogonalProjection_eq_zero_iff.mpr (unused_second_image_orthogonal C _ g U h v.2)
  have hSp (v : V) : Dp v=0 :=
    Submodule.orthogonalProjection_eq_zero_iff.mpr (primed_unused_second_image_orthogonal C _ g U h v.2)
  have hDm (b : B) : D (moved b)=D b := by
    change D (b-(shift b:B))=D b
    rw [map_sub,hS (shift b),sub_zero]
  have hDpm (b : B) : Dp (moved b)=Dp b := by
    change Dp (b-(shift b:B))=Dp b
    rw [map_sub,hSp (shift b),sub_zero]
  have qResidual (b : B) : q b =
      ‖Spᗮ.orthogonalProjection (Cp h (moved b))‖^2 -
      ‖Sᗮ.orthogonalProjection (C h (moved b))‖^2 := by
    have H := g h h (moved b) (moved b)
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at H
    have Hn : ‖C h (moved b)‖^2=‖Cp h (moved b)‖^2 := by exact_mod_cast H.symm
    have Ho := Submodule.norm_sq_eq_add_norm_sq_projection (C h (moved b)) S
    have Hop := Submodule.norm_sq_eq_add_norm_sq_projection (Cp h (moved b)) Sp
    change ‖C h (moved b)‖^2=‖D (moved b)‖^2+_ at Ho
    change ‖Cp h (moved b)‖^2=‖Dp (moved b)‖^2+_ at Hop
    rw [hDm] at Ho
    rw [hDpm] at Hop
    dsimp only [q]
    linarith
  have nonneg (b : B) (hb : N b=0) : 0≤q b := by
    have hz : Sᗮ.orthogonalProjection (C h (moved b))=0 := congrArg (fun v : R => v.1) hb
    rw [qResidual,hz,norm_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero]
    positivity
  let w : Option ι→B := fun i=>i.elim z v
  have allNeg (i : Option ι) : ‖D (w i)‖^2-‖Dp (w i)‖^2<0 := by
    cases i with
    | none => exact hNeg
    | some i => exact neg i
  have allOrth (i j : Option ι) (hij : i≠j) :
      ⟪D (w i),D (w j)⟫_ℂ=0 ∧ ⟪Dp (w i),Dp (w j)⟫_ℂ=0 := by
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j =>
        constructor
        · change ⟪D z,D (v j)⟫_ℂ=0
          rw [←inner_conj_symm,(extOrth j).1,map_zero]
        · change ⟪Dp z,Dp (v j)⟫_ℂ=0
          rw [←inner_conj_symm,(extOrth j).2,map_zero]
    | some i =>
      cases j with
      | none => exact extOrth i
      | some j => exact orth i j (fun he=>hij (congrArg some he))
  let T : (Option ι → ℂ) →ₗ[ℂ] B := ∑ i, (LinearMap.proj i).smulRight (w i)
  have hT (x : Option ι → ℂ) : T x=∑ i, x i • w i := by
    simp [T,LinearMap.sum_apply,LinearMap.smulRight_apply]
  have hNq (x : Option ι → ℂ) (hx : x≠0) : q (T x)<0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    change x i≠0 at hi
    change ‖D (T x)‖^2-‖Dp (T x)‖^2<0
    rw [hT,map_sum,map_sum]
    simp_rw [map_smul]
    rw [squared_norm_orthogonal_finite_sum (fun i => D (w i)) (fun i j hij => (allOrth i j hij).1),
      squared_norm_orthogonal_finite_sum (fun i => Dp (w i)) (fun i j hij => (allOrth i j hij).2),
      ←Finset.sum_sub_distrib]
    simp_rw [←mul_sub]
    have H := Finset.sum_lt_sum
      (fun j (_ : j ∈ (Finset.univ : Finset (Option ι))) => mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg (x j)) (allNeg j).le)
      (⟨i,Finset.mem_univ i,mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr hi) (allNeg i)⟩ :
        ∃ j ∈ (Finset.univ : Finset (Option ι)), Complex.normSq (x j)*(‖D (w j)‖^2-‖Dp (w j)‖^2) < (0:ℝ))
    simpa only [Finset.sum_const_zero] using H
  have inj : Function.Injective (N.comp T) := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    by_contra H
    exact (not_lt_of_ge (nonneg (T x) hx)) (hNq x H)
  have hcard := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_option] at hcard
  omega

end PPTRank

#print axioms PPTRank.actual_saturated_nonnegative_inner_form_at_every_good_slice
