import Suite.RankV10SingletonExternalPureClass
import Suite.RankV10ActualSmallRectangleDescent
import Suite.RankV10ProductFreeStrictLocalRank
import Suite.RankV10NormalRow
import Suite.RankV10Assemble
import Suite.RankV10OperatorQuadratic
namespace PPTRank
open scoped Matrix ComplexOrder InnerProductSpace BigOperators
set_option maxHeartbeats 3700000

/-- Actual source surplus-one no-saturation, preserving all
hypotheses of a literal extreme PPT operator. Every maximal old
zero-surplus split charges at least two second coordinates for
each old first direction, hence n ≥ 2a−3. -/
theorem literal_extreme_surplus_one_local_dimension_unsaturation
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C₀ a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C₀ a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C₀ a b=0) → b=0)
    (hA : 3 ≤ Module.finrank ℂ A) (hB : 0 < Module.finrank ℂ B)
    (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (e : Basis I ℂ A) (f : Basis J ℂ B) (M : Matrix (I×J) (I×J) ℂ)
    (hM : M=actualGramMatrix (fun p : I×J => C₀ (e p.1) (f p.2)))
    (extreme : ∀ Y Z, Y+Z=M → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • M)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin)) :
    2*Module.finrank ℂ A-3 ≤ Module.finrank ℂ B := by
  have htwo (b : B) (hb : b≠0) : 2≤Module.finrank ℂ (LinearMap.range (C₀.flip b)) := by
    have hp : Module.finrank ℂ (LinearMap.range (C₀.flip b))≠0 := by
      intro H
      have hz := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp H)
      exact hb (fullB b fun a => DFunLike.congr_fun hz a)
    by_contra! H
    have hr : Module.finrank ℂ (LinearMap.range (C₀.flip b))=1 := by omega
    exact literal_extreme_rank_ge_two_has_no_rank_one_second_slice C₀ (fun a b => Cp a b) g fullB
      b hb hr e f M hM extreme hRank
  obtain ⟨b₀,U,H,hb₀,hU,hComp,hu,hp,hs,hV,hmax⟩ :=
    actual_surplus_one_maximal_zero_fiber_exactly_two C₀ (fun a b => Cp a b) g hA hB hE htwo
  have hOld := literal_extreme_zero_surplus_old_second_dimension_at_least_twice_first
    C₀ Cp g fullA U hs e f M hM extreme hRank
  have hDim := Submodule.finrank_add_eq_of_isCompl hComp
  unfold localRankB at hOld
  omega

#print axioms literal_extreme_surplus_one_local_dimension_unsaturation


/-- Actual whole-old projected coordinate matrices before grouping
into proportionality classes. One genuine old direction simultaneously
normalizes every pure coordinate. The primed matrix is the adjoint and
different functional classes have exactly zero off-block coefficients. -/
theorem actual_old_pure_coordinates_normalized_crossed_matrices
    {A B E E' I : Type} [Fintype I]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C₀ a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (Q : Submodule ℂ B)
    (e : Basis I ℂ Q) (l : I → U →ₗ[ℂ] ℂ) (v : I → E)
    (hON : Orthonormal ℂ v) (hn : ∀ i, l i≠0)
    (old : ∀ (u : U) i, C₀ u (e i)=l i u • v i) :
    ∃ (u₀ : U) (w : I → E') (M : A →ₗ[ℂ] Matrix I I ℂ),
      (∀ i, l i u₀≠0) ∧ Orthonormal ℂ w ∧
      (∀ i, C₀ u₀ ((l i u₀)⁻¹ • (e i:B))=v i ∧
        Cp u₀ ((l i u₀)⁻¹ • (e i:B))=w i) ∧
      (∀ a i j,
        M a i j=inner (𝕜:=ℂ) (v i) (C₀ a ((l j u₀)⁻¹ • (e j:B))) ∧
        (M a)ᴴ i j=inner (𝕜:=ℂ) (w i) (Cp a ((l j u₀)⁻¹ • (e j:B)))) ∧
      (∀ i j, (¬∃ c : ℂ, l i=c • l j) → ∀ a, M a i j=0) := by
  classical
  let s := Finset.univ.image (fun i => LinearMap.ker (l i))
  have hs : ∀ P ∈ s, P ≠ ⊤ := by
    intro P hP he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hP
    exact hn i (LinearMap.ker_eq_top.mp he)
  obtain ⟨u₀,hu₀⟩ := exists_avoiding_finset_proper_complex_submodules s hs
  have hval (i : I) : l i u₀≠0 := fun h =>
    hu₀ (LinearMap.ker (l i)) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) h
  let b (i : I) : B := (l i u₀)⁻¹ • (e i:B)
  let w (i : I) : E' := Cp u₀ (b i)
  have he (i : I) : C₀ u₀ (b i)=v i := by
    change C₀ u₀ ((l i u₀)⁻¹ • (e i:B))=_
    rw [map_smul,old,smul_smul,inv_mul_cancel₀ (hval i),one_smul]
  have hinner (i j : I) : inner (𝕜:=ℂ) (w i) (w j)=inner (𝕜:=ℂ) (v i) (v j) := by
    have H := g u₀ u₀ (b i) (b j)
    change inner (𝕜:=ℂ) (w i) (w j) = inner (𝕜:=ℂ) (C₀ u₀ (b i)) (C₀ u₀ (b j)) at H
    rw [he,he] at H
    exact H
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner]
    exact orthonormal_iff_ite.mp hON i j
  let M : A →ₗ[ℂ] Matrix I I ℂ :=
    { toFun := fun a => Matrix.of fun i j => inner (𝕜:=ℂ) (v i) (C₀ a (b j))
      map_add' := fun a c => by
        ext i j
        simp [map_add C₀,LinearMap.add_apply,inner_add_right]
      map_smul' := fun c a => by
        ext i j
        simp [map_smul C₀,LinearMap.smul_apply,inner_smul_right,smul_eq_mul] }
  have hM (a : A) (i j : I) : (M a)ᴴ i j=inner (𝕜:=ℂ) (w i) (Cp a (b j)) := by
    have H := g a u₀ (b j) (b i)
    change inner (𝕜:=ℂ) (Cp a (b j)) (w i)=inner (𝕜:=ℂ) (C₀ u₀ (b j)) (C₀ a (b i)) at H
    rw [he] at H
    change star (inner (𝕜:=ℂ) (v j) (C₀ a (b i)))=inner (𝕜:=ℂ) (w i) (Cp a (b j))
    rw [←H]
    exact inner_conj_symm _ _
  refine ⟨u₀,w,M,hval,hw,fun i => ⟨he i,rfl⟩,fun a i j => ⟨rfl,hM a i j⟩,?_⟩
  intro i j hprop a
  have hExt : l i ∉ Submodule.span ℂ (Set.range (fun _ : Unit => l j)) := by
    intro H
    rw [show Set.range (fun _ : Unit => l j)={l j} by simp] at H
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp H
    exact hprop ⟨c,hc.symm⟩
  obtain ⟨u,hui,huj⟩ := normalized_external_input (l i) (fun _ : Unit => l j) hExt
  have hi : C₀ u (b i)=(l i u₀)⁻¹ • v i := by
    change C₀ u ((l i u₀)⁻¹ • (e i:B))=_
    rw [map_smul,old,hui,one_smul]
  have hj : C₀ u (b j)=0 := by
    change C₀ u ((l j u₀)⁻¹ • (e j:B))=0
    rw [map_smul,old,huj (),zero_smul,smul_zero]
  have hp := (paired_zeros g u (b j)).mp hj
  have h := g a u (b i) (b j)
  change inner (𝕜:=ℂ) (Cp a (b i)) (Cp u (b j)) =
    inner (𝕜:=ℂ) (C₀ u (b i)) (C₀ a (b j)) at h
  rw [hp,inner_zero_right,hi,inner_smul_left] at h
  have hs0 : (starRingEnd ℂ) ((l i u₀)⁻¹) ≠ 0 := by
    simpa only [starRingEnd_apply,star_ne_zero] using inv_ne_zero (hval i)
  exact (mul_eq_zero.mp h.symm).resolve_left hs0

#print axioms actual_old_pure_coordinates_normalized_crossed_matrices


/-- Non-normality from actual original-basis matrices need not assume
one chosen original basis vector is an old input. A genuine old
normalizing vector of arbitrary coordinates is enough. -/
theorem literal_extreme_normalized_external_matrix_has_nonnormal_direction
    {A B E E' I₀ J₀ n : Type} [Fintype I₀] [Fintype J₀]
    [Fintype n] [Nonempty n] [DecidableEq n]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C₀ a b) (fun a b => Cp a b))
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀ => C₀ (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • X)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range X.mulVecLin))
    (J : EuclideanSpace ℂ n →ₗᵢ[ℂ] E) (Jp : EuclideanSpace ℂ n →ₗᵢ[ℂ] E')
    (P : B →ₗ[ℂ] EuclideanSpace ℂ n) (hP : Function.Surjective P)
    (M : A →ₗ[ℂ] Matrix n n ℂ) (u₀ : A) (hu₀ : M u₀=1)
    (row : ∀ a b v, inner (𝕜:=ℂ) (J v) (C₀ a b)=
      inner (𝕜:=ℂ) v (Matrix.toEuclideanLin (M a) (P b)))
    (rowp : ∀ a b v, inner (𝕜:=ℂ) (Jp v) (Cp a b)=
      inner (𝕜:=ℂ) v (Matrix.toEuclideanLin (M a)ᴴ (P b))) :
    ∃ a, (M a)ᴴ*M a ≠ M a*(M a)ᴴ := by
  classical
  by_contra! H
  obtain ⟨w,hw,eig⟩ := common_eigenvector_of_normal_linear_family M H
  choose μ hμ hμp using eig
  have hW : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let v := (↑‖w‖⁻¹ : ℂ) • w
  have hv : ‖v‖=1 := by
    rw [show v = (‖w‖⁻¹ : ℝ) • w by rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hW]
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have hvv : inner (𝕜:=ℂ) v v=1 := by rw [inner_self_eq_norm_sq_to_K,hv]; norm_num
  have hJ : inner (𝕜:=ℂ) (J v) (J v)=1 := by simpa only [LinearIsometry.inner_map_map] using hvv
  have hJp : inner (𝕜:=ℂ) (Jp v) (Jp v)=1 := by simpa only [LinearIsometry.inner_map_map] using hvv
  have hvE (a : A) : Matrix.toEuclideanLin (M a) v=μ a • v := by
    simp only [v,map_smul,hμ,smul_smul,mul_comm]
  have hvEp (a : A) : Matrix.toEuclideanLin (M a)ᴴ v=star (μ a) • v := by
    simp only [v,map_smul,hμp,smul_smul,mul_comm]
  let F : A →ₗ[ℂ] (EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) :=
    Matrix.toEuclideanLin.toLinearMap.comp M
  let α : A →ₗ[ℂ] ℂ := (innerSL ℂ v).toLinearMap.comp (F.flip v)
  let β : B →ₗ[ℂ] ℂ := (innerSL ℂ v).toLinearMap.comp P
  have ha (a : A) : α a=μ a := by
    change inner (𝕜:=ℂ) v (Matrix.toEuclideanLin (M a) v)=μ a
    rw [hvE,inner_smul_right,hvv,mul_one]
  have ha₀ : α u₀=1 := by
    change inner (𝕜:=ℂ) v (Matrix.toEuclideanLin (M u₀) v)=1
    have hI : Matrix.toEuclideanLin (1:Matrix n n ℂ) v=v := by
      apply (EuclideanSpace.equiv n ℂ).injective
      change (WithLp.equiv 2 (n → ℂ)) (Matrix.toEuclideanLin (1:Matrix n n ℂ) v) =
        (WithLp.equiv 2 (n → ℂ)) v
      rw [Matrix.piLp_equiv_toEuclideanLin_apply,Matrix.one_mulVec]
    rw [hu₀,hI,hvv]
  have hβ : ∃ y, β y=1 := by
    obtain ⟨y,hy⟩ := hP v
    exact ⟨y,by change inner (𝕜:=ℂ) v (P y)=1; rw [hy,hvv]⟩
  obtain ⟨y,hy⟩ := hβ
  have haIdx : ∃ i : I₀, α (a i) ≠ 0 := by
    by_contra! hNo
    have hh : α=0 := a.ext fun j => by simpa only [LinearMap.zero_apply] using hNo j
    rw [hh,LinearMap.zero_apply] at ha₀
    exact zero_ne_one ha₀
  have hbIdx : ∃ j : J₀, β (b j) ≠ 0 := by
    by_contra! hNo
    have hh : β=0 := b.ext fun j => by simpa only [LinearMap.zero_apply] using hNo j
    rw [hh,LinearMap.zero_apply] at hy
    exact zero_ne_one hy
  obtain ⟨i,hi⟩ := haIdx
  obtain ⟨j,hj⟩ := hbIdx
  have ro (x : A) (y : B) : inner (𝕜:=ℂ) (J v) (C₀ x y)=α x*β y := by
    rw [row,external_matrix_adjoint_action_inner,hvEp,inner_smul_left,starRingEnd_apply,star_star,ha]
    rfl
  have rp (x : A) (y : B) : inner (𝕜:=ℂ) (Jp v) (Cp x y)=star (α x)*β y := by
    rw [rowp,external_matrix_adjoint_action_inner,Matrix.conjTranspose_conjTranspose,hvE,
      inner_smul_left,starRingEnd_apply,ha]
    rfl
  have nr (q : I₀→ℂ) (r : J₀→ℂ) (c : ℂ) : X ≠ c • productRowGram q r := by
    intro H
    rw [H] at hRank
    exact (not_lt_of_ge hRank) ((scalar_productRowGram_rank_le_one q r c).trans_lt (by decide))
  let C : I₀ → J₀ → E := fun i j => C₀ (a i) (b j)
  let C' : I₀ → J₀ → E' := fun i j => Cp (a i) (b j)
  have gg : CrossGram C C' := fun i x j y => g (a i) (a x) (b j) (b y)
  exact extreme_nonproduct_excludes_abstract_matched_rows C C' gg X hX extreme nr
    (J v) (Jp v) (fun i => α (a i)) (fun j => β (b j))
    (fun i j => ro (a i) (b j)) (fun i j => rp (a i) (b j)) ⟨i,j,mul_ne_zero hi hj⟩
    (matched_product_row_split gg _ _ hJ hJp _ _ (fun i j => ro (a i) (b j)) (fun i j => rp (a i) (b j)))

#print axioms literal_extreme_normalized_external_matrix_has_nonnormal_direction


/-- Squared norm of the actual orthogonal projection in a finite
orthonormal family is the sum of its genuine coordinate squares. -/
theorem projection_norm_square_in_finite_orthonormal_span
    {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (v : I → E) (hv : Orthonormal ℂ v) (x : E) :
    ‖(Submodule.span ℂ (Set.range v)).orthogonalProjection x‖^2 =
      ∑ i, Complex.normSq (inner (𝕜:=ℂ) (v i) x) := by
  classical
  let S := Submodule.span ℂ (Set.range v)
  let a (i : I) := inner (𝕜:=ℂ) (v i) x
  let y := ∑ i, a i • v i
  have hON (i j : I) : inner (𝕜:=ℂ) (v i) (v j)=if i=j then 1 else 0 :=
    orthonormal_iff_ite.mp hv i j
  have hy : y ∈ S := S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have hxy (i : I) : inner (𝕜:=ℂ) (v i) (x-y)=0 := by
    rw [inner_sub_right]
    change a i - inner (𝕜:=ℂ) (v i) (∑ j, a j • v j)=0
    rw [inner_sum]
    simp_rw [inner_smul_right,hON]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Ne.symm h]
    · simp
  have hproj : S.orthogonalProjectionFn x=y := by
    apply Submodule.eq_orthogonalProjectionFn_of_mem_of_inner_eq_zero hy
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i,rfl⟩
      rw [←inner_conj_symm,hxy,starRingEnd_apply,star_zero]
    · simp
    · intro u v _ _ hu hv
      simp [inner_add_right,hu,hv]
    · intro c u _ hu
      simp [inner_smul_right,hu]
  change ‖S.orthogonalProjection x‖^2=_
  have hh : ‖S.orthogonalProjection x‖=‖y‖ := congrArg norm hproj
  rw [hh]
  have hyN := squared_norm_orthogonal_finite_sum v
    (fun i j h => by rw [hON,if_neg h]) a
  simpa only [hv.norm_eq_one,one_pow,mul_one] using hyN

#print axioms projection_norm_square_in_finite_orthonormal_span

/-- The actual whole old-coordinate Gram projection difference is
exactly the literal commutator quadratic form provided by the
crossed matrix coordinates, before grouping into classes. -/
theorem actual_old_coordinate_projection_norm_difference
    {A B E E' I : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (v : I → E) (w : I → E') (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w)
    (b : I → B) (M : A → Matrix I I ℂ)
    (coeff : ∀ a i j, M a i j=inner (𝕜:=ℂ) (v i) (C₀ a (b j)) ∧
      (M a)ᴴ i j=inner (𝕜:=ℂ) (w i) (Cp a (b j)))
    (h : A) (x : I → ℂ) :
    let S := Submodule.span ℂ (Set.range v)
    let Sp := Submodule.span ℂ (Set.range w)
    let y := ∑ j, x j • b j
    ‖S.orthogonalProjection (C₀ h y)‖^2-‖Sp.orthogonalProjection (Cp h y)‖^2 =
      (star x ⬝ᵥ (((M h)ᴴ*M h - M h*(M h)ᴴ) *ᵥ x)).re := by
  dsimp only
  rw [projection_norm_square_in_finite_orthonormal_span v hv,
    projection_norm_square_in_finite_orthonormal_span w hw]
  have hV (i : I) :
      inner (𝕜:=ℂ) (v i) (C₀ h (∑ j, x j • b j)) = (M h *ᵥ x) i := by
    simp only [map_sum,inner_sum,map_smul,inner_smul_right,←(coeff h _ _).1,Matrix.mulVec,dotProduct,mul_comm]
  have hW (i : I) :
      inner (𝕜:=ℂ) (w i) (Cp h (∑ j, x j • b j)) = ((M h)ᴴ *ᵥ x) i := by
    simp only [map_sum,inner_sum,map_smul,inner_smul_right,←(coeff h _ _).2,Matrix.mulVec,dotProduct,mul_comm]
  simp_rw [hV,hW]
  let y := (WithLp.equiv 2 (I → ℂ)).symm x
  have hf := projected_adjoint_norm_diff_eq_commutator (M h) y
  have h1 : (WithLp.equiv 2 (I → ℂ)) y=x := (WithLp.equiv 2 (I → ℂ)).apply_symm_apply _
  rw [h1] at hf
  have hn (N : Matrix I I ℂ) :
      ‖Matrix.toEuclideanLin N y‖^2=∑ i, Complex.normSq ((N *ᵥ x) i) := by
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro i _
    have he := congrFun (Matrix.piLp_equiv_toEuclideanLin_apply N y) i
    rw [h1] at he
    change ((Matrix.toEuclideanLin N y) i)=(N *ᵥ x) i at he
    rw [he,Complex.sq_norm]
  rw [hn,hn] at hf
  exact hf

#print axioms actual_old_coordinate_projection_norm_difference

end PPTRank
