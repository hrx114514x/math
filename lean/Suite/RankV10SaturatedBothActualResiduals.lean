import Suite.RankV10LiteralEdgeBoundBase
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000
section
variable {A B F F' : Type*} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
theorem actual_rank_residual_shift_at_old_zero_fiber_injective
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (gram : CrossGram (fun a b => C a b) Cp)
    (U : Submodule ℂ A) (h : A) (hh : Function.Injective (fun b : zeroFiber C U => C h b)) (d : ℕ)
    (dimE : Module.finrank ℂ F = Module.finrank ℂ B + d) :
    let V := zeroFiber C U
    let S := gramSpan C U ⊤
    ∃ (shift : B →ₗ[ℂ] V) (R : Submodule ℂ Sᗮ),
      (∀ b : B, (Sᗮ).orthogonalProjection (C h (b - (shift b : B))) ∈ R) ∧
      Module.finrank ℂ R + surplus C U = d := by
  classical
  let V := zeroFiber C U
  let S := gramSpan C U ⊤
  let N : B →ₗ[ℂ] Sᗮ := Sᗮ.orthogonalProjection.toLinearMap.comp (C h)
  let I : V →ₗ[ℂ] Sᗮ := N.domRestrict V
  have hI (v : V) : ((I v : Sᗮ) : F) = C h v.1 := by
    have hv := unused_second_image_orthogonal C Cp gram U h v.2
    change (Sᗮ.orthogonalProjection (C h v.1) : F) = C h v.1
    exact (Submodule.orthogonalProjection_eq_self_iff).mpr hv
  have inj : Function.Injective I := by
    intro v w he
    apply hh
    simpa only [hI] using congrArg (fun a : Sᗮ => a.1) he
  let T := LinearMap.range I
  let eqv : V ≃ₗ[ℂ] T := LinearEquiv.ofInjective I inj
  let shift : B →ₗ[ℂ] V :=
    eqv.symm.toLinearMap.comp (T.orthogonalProjection.toLinearMap.comp N)
  refine ⟨shift,Tᗮ,?_,?_⟩
  · intro b
    have he : I (shift b) = (T.orthogonalProjection (N b) : Sᗮ) := by
      change (eqv (eqv.symm (T.orthogonalProjection (N b))) : Sᗮ) = _
      rw [LinearEquiv.apply_symm_apply]
    change N (b - (shift b : B)) ∈ Tᗮ
    rw [map_sub]
    change N b - I (shift b) ∈ Tᗮ
    rw [he]
    exact T.sub_orthogonalProjection_mem_orthogonal (N b)
  · have hV := eqv.finrank_eq
    have hS := S.finrank_add_finrank_orthogonal
    have hT := T.finrank_add_finrank_orthogonal
    have hB := Submodule.finrank_le V
    have hl := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram C Cp gram) U
    change Module.finrank ℂ B - Module.finrank ℂ V ≤ Module.finrank ℂ S at hl
    change Module.finrank ℂ Tᗮ +
      (Module.finrank ℂ S - (Module.finrank ℂ B - Module.finrank ℂ V)) = d
    omega

end

#print axioms actual_rank_residual_shift_at_old_zero_fiber_injective

/-- At exact all-external saturation, the same genuine second shift
eliminates both residuals on every orthogonal zero-difference column.
No rank assumption on the residual maps beyond the actual rank budget
is supplied by the caller. -/
theorem actual_saturated_zero_inner_difference_kills_both_shifted_residuals
    {A B E E' ι : Type*} [Fintype ι]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (h : A) (hinj : Function.Injective (fun b : zeroFiber C U => C h b)) (v : ι → B)
    (sat : Fintype.card ι+surplus C U=d) :
    let S := gramSpan C U ⊤
    let Sp := primedOldSpan (fun a b => Cp a b) U
    let D := S.orthogonalProjection.toLinearMap.comp (C h)
    let Dp := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
    (∀ i, ‖D (v i)‖^2-‖Dp (v i)‖^2<0) →
    (∀ i j, i≠j → ⟪D (v i),D (v j)⟫_ℂ=0 ∧ ⟪Dp (v i),Dp (v j)⟫_ℂ=0) →
    ∃ shift : B →ₗ[ℂ] zeroFiber C U, ∀ z : B, ‖D z‖^2-‖Dp z‖^2=0 →
      (∀ i, ⟪D (v i),D z⟫_ℂ=0 ∧ ⟪Dp (v i),Dp z⟫_ℂ=0) →
      Sᗮ.orthogonalProjection (C h (z-(shift z:B)))=0 ∧
      Spᗮ.orthogonalProjection (Cp h (z-(shift z:B)))=0 := by
  classical
  let V := zeroFiber C U
  let S := gramSpan C U ⊤
  let Sp := primedOldSpan (fun a b => Cp a b) U
  let D := S.orthogonalProjection.toLinearMap.comp (C h)
  let Dp := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
  change (∀ i, ‖D (v i)‖^2-‖Dp (v i)‖^2<0) →
    (∀ i j, i≠j → ⟪D (v i),D (v j)⟫_ℂ=0 ∧ ⟪Dp (v i),Dp (v j)⟫_ℂ=0) → _
  intro neg orth
  obtain ⟨shift,R,hR,hDim⟩ := actual_rank_residual_shift_at_old_zero_fiber_injective C _ g U h hinj d dimE
  refine ⟨shift,?_⟩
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
  let T : (ι → ℂ) →ₗ[ℂ] B := ∑ i, (LinearMap.proj i).smulRight (v i)
  have hT (x : ι → ℂ) : T x=∑ i, x i • v i := by
    simp [T,LinearMap.sum_apply,LinearMap.smulRight_apply]
  have hNq (x : ι → ℂ) (hx : x≠0) : q (T x)<0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    change x i≠0 at hi
    change ‖D (T x)‖^2-‖Dp (T x)‖^2<0
    rw [hT,map_sum,map_sum]
    simp_rw [map_smul]
    rw [squared_norm_orthogonal_finite_sum (fun i => D (v i)) (fun i j hij => (orth i j hij).1),
      squared_norm_orthogonal_finite_sum (fun i => Dp (v i)) (fun i j hij => (orth i j hij).2),
      ←Finset.sum_sub_distrib]
    simp_rw [←mul_sub]
    have H := Finset.sum_lt_sum
      (fun j (_ : j ∈ (Finset.univ : Finset ι)) => mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg (x j)) (neg j).le)
      (⟨i,Finset.mem_univ i,mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr hi) (neg i)⟩ :
        ∃ j ∈ (Finset.univ : Finset ι), Complex.normSq (x j)*(‖D (v j)‖^2-‖Dp (v j)‖^2) < (0:ℝ))
    simpa only [Finset.sum_const_zero] using H
  have inj : Function.Injective (N.comp T) := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    by_contra H
    exact (not_lt_of_ge (nonneg (T x) hx)) (hNq x H)
  have hdim : Module.finrank ℂ (ι → ℂ)=Module.finrank ℂ R := by
    rw [Module.finrank_fintype_fun_eq_card]
    omega
  have onto : Function.Surjective (N.comp T) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp inj
  intro z hz extOrth
  have hNz : N z=0 := by
    by_contra hNz
    obtain ⟨x,hx⟩ := onto (-N z)
    have hx0 : x≠0 := by
      intro H
      rw [H,map_zero] at hx
      exact hNz (neg_eq_zero.mp hx.symm)
    have ho : N (T x+z)=0 := by
      rw [map_add,show N (T x)= -N z from hx,neg_add_cancel]
    have o₁ : ⟪D (T x),D z⟫_ℂ=0 := by
      rw [hT,map_sum,sum_inner]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul,inner_smul_left,(extOrth i).1,mul_zero]
    have o₂ : ⟪Dp (T x),Dp z⟫_ℂ=0 := by
      rw [hT,map_sum,sum_inner]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul,inner_smul_left,(extOrth i).2,mul_zero]
    have add : q (T x+z)=q (T x)+q z := by
      change ‖D (T x+z)‖^2-‖Dp (T x+z)‖^2=_
      rw [map_add,map_add]
      have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o₁
      have hsp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o₂
      dsimp only [q]
      linarith
    have hQ := nonneg (T x+z) ho
    rw [add,show q z=0 from hz,add_zero] at hQ
    exact (not_lt_of_ge hQ) (hNq x hx0)
  have hu : Sᗮ.orthogonalProjection (C h (moved z))=0 := congrArg (fun v : R => v.1) hNz
  have hp : Spᗮ.orthogonalProjection (Cp h (moved z))=0 := by
    have H := qResidual z
    rw [show q z=0 from hz,hu,norm_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero] at H
    have hn : ‖Spᗮ.orthogonalProjection (Cp h (moved z))‖=0 := by nlinarith
    exact norm_eq_zero.mp hn
  exact ⟨hu,hp⟩

#print axioms actual_saturated_zero_inner_difference_kills_both_shifted_residuals

private theorem inner_old_axis_orthogonalProjectionFn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (x y : E) (hx : x ∈ S) :
    ⟪x,S.orthogonalProjectionFn y⟫_ℂ=⟪x,y⟫_ℂ := by
  have H := (Submodule.mem_orthogonal S _).mp (Submodule.sub_orthogonalProjection_mem_orthogonal y) x hx
  change ⟪x,y-S.orthogonalProjectionFn y⟫_ℂ=0 at H
  rw [inner_sub_right] at H
  exact (sub_eq_zero.mp H).symm

/-- The actual grouped geometry gives a simultaneous genuine second
shift annihilating both residuals on every inner zero-difference input. -/
theorem actual_grouped_saturation_kills_both_residuals_on_zero_inner_form
    {A B E E' ι : Type} [Fintype ι]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (noRows : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (l : ι → U →ₗ[ℂ] ℂ)
    (n K : ι → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    (emb : ∀ i, EuclideanSpace ℂ (n i) →ₗ[ℂ] B)
    (P : ∀ i, B →ₗ[ℂ] EuclideanSpace ℂ (n i))
    (hP : ∀ i x, P i (emb i x)=x)
    (crossP : ∀ i j, i≠j → ∀ x, P i (emb j x)=0)
    (J : ∀ i, EuclideanSpace ℂ (n i) →ₗᵢ[ℂ] E)
    (Jp : ∀ i, EuclideanSpace ℂ (n i) →ₗᵢ[ℂ] E')
    (old : ∀ (u : U) i x, C u (emb i x)=l i u • J i x)
    (oldp : ∀ (u : U) i x, Cp u (emb i x)=star (l i u) • Jp i x)
    (u₀ : ι → U) (hu₀ : ∀ i, l i (u₀ i)=1)
    (gen : ∀ i, K i → B)
    (cover : ∀ i b, b-emb i (P i b) ∈ Submodule.span ℂ (Set.range (gen i)))
    (sep : ∀ i k, ∃ u : U, l i u=1 ∧ C u (gen i k)=0)
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B + d)
    (sat : Fintype.card ι + surplus C U=d) :
    let S := gramSpan C U ⊤
    let Sp := primedOldSpan (fun a b => Cp a b) U
    ∃ (h : A) (shift : B →ₗ[ℂ] zeroFiber C U), Function.Injective (C h) ∧
      ∀ z : B, (∀ i, P i z=0) →
        ‖S.orthogonalProjection (C h z)‖^2 - ‖Sp.orthogonalProjection (Cp h z)‖^2=0 →
        Sᗮ.orthogonalProjection (C h (z-(shift z:B)))=0 ∧
        Spᗮ.orthogonalProjection (Cp h (z-(shift z:B)))=0 := by
  classical
  let S := gramSpan C U ⊤
  let Sp := primedOldSpan (fun a b => Cp a b) U
  choose M hn row rowp proj projp using
    (fun i => normalized_group_whole_old_projections C Cp g U (l i) (emb i) (P i) (hP i)
      (J i) (Jp i) (fun u => old u i) (fun u => oldp u i) (u₀ i) (hu₀ i)
      (gen i) (cover i) (sep i))
  have hit (i : ι) : ∃ h : A, (M i h)ᴴ*M i h ≠ M i h*(M i h)ᴴ :=
    row_exclusion_normalized_external_matrix_has_nonnormal_direction (E:=E) (E':=E') (n:=n i)
      C Cp g noRows (J i) (Jp i) (P i) (fun x => ⟨emb i x,hP i x⟩)
      (M i) (u₀ i) (hn i) (row i) (rowp i)
  obtain ⟨h,hh,hn⟩ := exists_simultaneously_nonnormal_injective C n M
    (exists_injective_ppt_slice C (fun a b => Cp a b) g fullB) hit
  choose x hx using (fun i => nonnormal_negative_matrix_test (M i h) (hn i))
  let L (i : ι) := (WithLp.equiv 2 (n i → ℂ)).symm
  let v (i : ι) := emb i (L i (x i))
  let D := S.orthogonalProjection.toLinearMap.comp (C h)
  let Dp := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
  have hp (i : ι) (y : EuclideanSpace ℂ (n i)) : C (u₀ i) (emb i y)=J i y := by
    rw [old,hu₀,one_smul]
  have hpp (i : ι) (y : EuclideanSpace ℂ (n i)) : Cp (u₀ i) (emb i y)=Jp i y := by
    rw [oldp,hu₀,star_one,one_smul]
  have neg (i : ι) : ‖D (v i)‖^2 - ‖Dp (v i)‖^2<0 := by
    change ‖S.orthogonalProjectionFn (C h (emb i (L i (x i))))‖^2 -
      ‖Sp.orthogonalProjectionFn (Cp h (emb i (L i (x i))))‖^2<0
    rw [proj,projp,LinearIsometry.norm_map,LinearIsometry.norm_map,
      projected_adjoint_norm_diff_eq_commutator]
    exact hx i
  have orth (i j : ι) (hij : i≠j) : ⟪D (v i),D (v j)⟫_ℂ=0 ∧ ⟪Dp (v i),Dp (v j)⟫_ℂ=0 := by
    change ⟪S.orthogonalProjectionFn (C h (v i)),S.orthogonalProjectionFn (C h (v j))⟫_ℂ=0 ∧
      ⟪Sp.orthogonalProjectionFn (Cp h (v i)),Sp.orthogonalProjectionFn (Cp h (v j))⟫_ℂ=0
    dsimp only [v]
    rw [proj,proj,projp,projp]
    constructor
    · rw [←hp j,row,crossP i j hij,map_zero,inner_zero_right]
    · rw [←hpp j,rowp,crossP i j hij,map_zero,inner_zero_right]
  obtain ⟨shift,hshift⟩ := actual_saturated_zero_inner_difference_kills_both_shifted_residuals
    C Cp g U d dimE h (fun x y hxy => Subtype.ext (hh hxy)) v sat neg orth
  refine ⟨h,shift,hh,?_⟩
  intro z hz hQ
  have innerOrth (i : ι) : ⟪D (v i),D z⟫_ℂ=0 ∧ ⟪Dp (v i),Dp z⟫_ℂ=0 := by
    have hS (y : EuclideanSpace ℂ (n i)) : J i y ∈ S := by
      rw [←hp]
      exact Submodule.subset_span ⟨u₀ i,(u₀ i).2,emb i y,Submodule.mem_top,rfl⟩
    have hSp (y : EuclideanSpace ℂ (n i)) : Jp i y ∈ Sp := by
      rw [←hpp]
      exact Submodule.subset_span ⟨u₀ i,(u₀ i).2,emb i y,rfl⟩
    change ⟪S.orthogonalProjectionFn (C h (v i)),S.orthogonalProjectionFn (C h z)⟫_ℂ=0 ∧
      ⟪Sp.orthogonalProjectionFn (Cp h (v i)),Sp.orthogonalProjectionFn (Cp h z)⟫_ℂ=0
    dsimp only [v]
    rw [proj,projp]
    constructor
    · rw [inner_old_axis_orthogonalProjectionFn _ _ _ (hS _),row,hz,map_zero,inner_zero_right]
    · rw [inner_old_axis_orthogonalProjectionFn _ _ _ (hSp _),rowp,hz,map_zero,inner_zero_right]
  exact hshift z hQ innerOrth

#print axioms actual_grouped_saturation_kills_both_residuals_on_zero_inner_form

end PPTRank
