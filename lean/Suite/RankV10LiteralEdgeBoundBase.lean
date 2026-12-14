import Suite.RankV10OriginalThreeD
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000

/-- No nonzero matched unit product row in the two actual Gram maps. -/
def NoMatchedProductRow {A B E E' : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A → B → E) (Cp : A → B → E') : Prop :=
  ∀ (u : E) (up : E') (l : A →ₗ[ℂ] ℂ) (r : B →ₗ[ℂ] ℂ),
    ⟪u,u⟫_ℂ=1 → ⟪up,up⟫_ℂ=1 → (∃ a b, l a*r b≠0) →
    (∀ a b, ⟪u,C a b⟫_ℂ=l a*r b) →
    (∀ a b, ⟪up,Cp a b⟫_ℂ=star (l a)*r b) → False
theorem row_exclusion_normalized_external_matrix_has_nonnormal_direction
    {A B E E' n : Type}
    [Fintype n] [Nonempty n] [DecidableEq n]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C₀ a b) (fun a b => Cp a b))
    (noRows : NoMatchedProductRow (fun a b => C₀ a b) (fun a b => Cp a b))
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
  have ro (x : A) (y : B) : inner (𝕜:=ℂ) (J v) (C₀ x y)=α x*β y := by
    rw [row,external_matrix_adjoint_action_inner,hvEp,inner_smul_left,starRingEnd_apply,star_star,ha]
    rfl
  have rp (x : A) (y : B) : inner (𝕜:=ℂ) (Jp v) (Cp x y)=star (α x)*β y := by
    rw [rowp,external_matrix_adjoint_action_inner,Matrix.conjTranspose_conjTranspose,hvE,
      inner_smul_left,starRingEnd_apply,ha]
    rfl
  exact noRows (J v) (Jp v) α β hJ hJp ⟨u₀,y,by rw [ha₀,hy]; simp⟩ ro rp

#print axioms row_exclusion_normalized_external_matrix_has_nonnormal_direction

theorem row_exclusion_grouped_external_count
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
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B + d) :
    Fintype.card ι + surplus C U ≤ d := by
  classical
  choose M hn row rowp proj projp using
    (fun i => normalized_group_whole_old_projections C Cp g U (l i) (emb i) (P i) (hP i)
      (J i) (Jp i) (fun u => old u i) (fun u => oldp u i) (u₀ i) (hu₀ i)
      (gen i) (cover i) (sep i))
  have hit (i : ι) : ∃ h : A, (M i h)ᴴ*M i h ≠ M i h*(M i h)ᴴ :=
    row_exclusion_normalized_external_matrix_has_nonnormal_direction (E:=E) (E':=E') (n:=n i)
    C Cp g noRows (J i) (Jp i) (P i) (fun x => ⟨emb i x,hP i x⟩)
    (M i) (u₀ i) (hn i) (row i) (rowp i)
  let L (i : ι) := (WithLp.equiv 2 (n i → ℂ)).symm
  let T (i : ι) : (n i → ℂ) →ₗ[ℂ] B := (emb i).comp (WithLp.linearEquiv 2 ℂ (n i → ℂ)).symm.toLinearMap
  apply external_count_from_nonnormal_coordinate_blocks C Cp g fullB U d dimE n T M hit
  · intro h i j hij x y
    change ⟪(gramSpan C U ⊤).orthogonalProjectionFn (C h (emb i (L i x))),
      (gramSpan C U ⊤).orthogonalProjectionFn (C h (emb j (L j y)))⟫_ℂ=0 ∧
      ⟪(primedOldSpan (fun a b => Cp a b) U).orthogonalProjectionFn (Cp h (emb i (L i x))),
      (primedOldSpan (fun a b => Cp a b) U).orthogonalProjectionFn (Cp h (emb j (L j y)))⟫_ℂ=0
    rw [proj,proj,projp,projp]
    have ho (z : EuclideanSpace ℂ (n j)) : C (u₀ j) (emb j z)=J j z := by
      rw [old,hu₀,one_smul]
    have hop (z : EuclideanSpace ℂ (n j)) : Cp (u₀ j) (emb j z)=Jp j z := by
      rw [oldp,hu₀,star_one,one_smul]
    constructor
    · rw [←ho,row,crossP i j hij,map_zero,inner_zero_right]
    · rw [←hop,rowp,crossP i j hij,map_zero,inner_zero_right]
  · intro h i x
    change ‖(gramSpan C U ⊤).orthogonalProjectionFn (C h (emb i (L i x)))‖^2 -
      ‖(primedOldSpan (fun a b => Cp a b) U).orthogonalProjectionFn (Cp h (emb i (L i x)))‖^2 = _
    rw [proj,projp,LinearIsometry.norm_map,LinearIsometry.norm_map]
    exact projected_adjoint_norm_diff_eq_commutator (M i h) (L i x)

#print axioms row_exclusion_grouped_external_count

theorem row_exclusion_external_count_of_core_span
    {A B E E' ι : Type} [Fintype ι]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (noRows : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (W : Submodule ℂ (U →ₗ[ℂ] ℂ))
    (l : ι → U →ₗ[ℂ] ℂ) (extW : ∀ i, l i ∉ W)
    (distinct : ∀ i j, i≠j → ¬∃ c : ℂ, l i=c • l j)
    (n : ι → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    (emb : ∀ i, EuclideanSpace ℂ (n i) →ₗ[ℂ] B)
    (P : ∀ i, B →ₗ[ℂ] EuclideanSpace ℂ (n i))
    (hP : ∀ i x, P i (emb i x)=x)
    (crossP : ∀ i j, i≠j → ∀ x, P i (emb j x)=0)
    (J : ∀ i, EuclideanSpace ℂ (n i) →ₗᵢ[ℂ] E)
    (old : ∀ (u : U) i x, C u (emb i x)=l i u • J i x)
    (rem : B →ₗ[ℂ] B)
    (split : ∀ y, y=rem y+∑ i, emb i (P i y))
    (innerColumns : ∀ u : U, (∀ w : W, w.1 u=0) → ∀ y, C u (rem y)=0)
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d) :
    Module.finrank ℂ U ≤ Module.finrank ℂ W + Fintype.card ι ∧
      Fintype.card ι + surplus C U ≤ d := by
  classical
  constructor
  · apply core_external_count_from_gram_columns C U W l fullA
    intro u hu hL y
    calc
      C u y=C u (rem y+∑ i, emb i (P i y)) := congrArg (C u) (split y)
      _=0 := by simp [map_sum,innerColumns u hu,old,hL]
  · have uExt (i : ι) : ∃ u : U, l i u=1 ∧ ∀ w : W, w.1 u=0 := by
      apply normalized_external_input (l i) (fun w : W => w.1)
      intro h
      exact extW i (Submodule.span_le.mpr (fun x hx => by obtain ⟨w,hw⟩ := (show x ∈ Set.range (fun w : W => w.1) from hx); rw [←hw]; exact w.2) h)
    choose u₀ hu₀ hcore using uExt
    let K (i : ι) := B ⊕ (Σ j : {j : ι // j≠i}, EuclideanSpace ℂ (n j.1))
    let gen (i : ι) : K i → B := Sum.elim rem (fun p => emb p.1.1 p.2)
    have cover (i : ι) (y : B) : y-emb i (P i y) ∈ Submodule.span ℂ (Set.range (gen i)) := by
      have hsum : y-emb i (P i y)=rem y+∑ j ∈ Finset.univ.erase i, emb j (P j y) := by
        have H := Finset.sum_erase_add (s:=Finset.univ) (fun j => emb j (P j y)) (Finset.mem_univ i)
        nth_rewrite 1 [split y]
        rw [←H,←add_assoc,add_sub_cancel_right]
      rw [hsum]
      refine (Submodule.span ℂ (Set.range (gen i))).add_mem (Submodule.subset_span ⟨Sum.inl y,rfl⟩) ?_
      apply Submodule.sum_mem
      intro j hj
      exact Submodule.subset_span ⟨Sum.inr ⟨⟨j,(Finset.mem_erase.mp hj).1⟩,P j y⟩,rfl⟩
    have sep (i : ι) (k : K i) : ∃ u : U, l i u=1 ∧ C u (gen i k)=0 := by
      cases k with
      | inl y => exact ⟨u₀ i,hu₀ i,innerColumns (u₀ i) (hcore i) y⟩
      | inr p =>
        obtain ⟨⟨j,hji⟩,x⟩ := p
        have hExt : l i ∉ Submodule.span ℂ (Set.range (fun _ : Unit => l j)) := by
          intro H
          rw [show Set.range (fun _ : Unit => l j)={l j} by simp] at H
          obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp H
          exact distinct i j hji.symm ⟨c,hc.symm⟩
        obtain ⟨u,hui,huj⟩ := normalized_external_input (l i) (fun _ : Unit => l j) hExt
        refine ⟨u,hui,?_⟩
        change C u (emb j x)=0
        rw [old,huj (),zero_smul]
    choose Jp oldp using (fun i => normalized_old_pure_group_has_primed_isometry C Cp g U
      (l i) (emb i) (J i) (fun u => old u i) (u₀ i) (hu₀ i))
    exact row_exclusion_grouped_external_count C Cp g fullB noRows U l n K
      emb P hP crossP J Jp old (fun u i => oldp i u) u₀ hu₀ gen cover sep d dimE

#print axioms row_exclusion_external_count_of_core_span

theorem row_exclusion_old_pure_basis_first_dimension_le_surplus
    {A B E E' I : Type} [Fintype I]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (noRows : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (Q : Submodule ℂ B) (hQ : IsCompl Q (zeroFiber C U))
    (e : Basis I ℂ Q) (l : I → U →ₗ[ℂ] ℂ) (v : I → E)
    (hON : Orthonormal ℂ v) (hn : ∀ i, l i≠0)
    (old : ∀ (u : U) i, C u (e i)=l i u • v i)
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d) :
    Module.finrank ℂ U + surplus C U ≤ d := by
  classical
  obtain ⟨u₀,w,M,hval,hw,hnorm,coeff,zero⟩ :=
    actual_old_pure_coordinates_normalized_crossed_matrices C Cp g U Q e l v hON hn old
  let V := zeroFiber C U
  let Qp := Q.linearProjOfIsCompl V hQ
  let R := V.subtype.comp (V.linearProjOfIsCompl Q hQ.symm)
  let μ (i : I) : U →ₗ[ℂ] ℂ := (l i u₀)⁻¹ • l i
  have hμ (i : I) : μ i u₀=1 := inv_mul_cancel₀ (hval i)
  let G := Set.range μ
  let tag : I → G := Set.rangeFactorization μ
  letI : Fintype G := Fintype.ofFinite G
  let n (j : G) := {i : I // tag i=j}
  letI (j : G) : Fintype (n j) := Fintype.ofFinite _
  letI (j : G) : DecidableEq (n j) := Classical.decEq _
  letI (j : G) : Nonempty (n j) := by
    obtain ⟨i,hi⟩ := j.2
    exact ⟨⟨i,Subtype.ext hi⟩⟩
  let sz (i : I) : ℂ := l i u₀
  let ez (i : I) : B := (sz i)⁻¹ • (e i : B)
  let coord (i : I) : B →ₗ[ℂ] ℂ :=
    sz i • ((LinearMap.proj i).comp (e.equivFun.toLinearMap.comp Qp))
  let P (j : G) : B →ₗ[ℂ] EuclideanSpace ℂ (n j) :=
    (WithLp.linearEquiv 2 ℂ (n j → ℂ)).symm.toLinearMap.comp (LinearMap.pi fun t : n j => coord t)
  let emb (j : G) : EuclideanSpace ℂ (n j) →ₗ[ℂ] B :=
    (∑ t : n j, (LinearMap.proj t).smulRight (ez t)).comp (WithLp.linearEquiv 2 ℂ (n j → ℂ)).toLinearMap
  have emb_eq (j : G) (x : EuclideanSpace ℂ (n j)) : emb j x=∑ t : n j, x t • ez t := by
    simp [emb,LinearMap.sum_apply,LinearMap.smulRight_apply]
  have P_eq (j : G) (y : B) (t : n j) : P j y t=coord t y := rfl
  have c_e (i k : I) : coord i (ez k)=if i=k then 1 else 0 := by
    have hs : Qp (e k : B)=e k := Submodule.linearProjOfIsCompl_apply_left hQ (e k)
    change sz i * (e.equivFun (Qp ((sz k)⁻¹ • (e k:B)))) i=_
    rw [map_smul,hs,map_smul]
    have he : (e.equivFun (e k)) i=if i=k then 1 else 0 := by
      simp [Basis.equivFun_apply,Basis.repr_self,Finsupp.single_apply,eq_comm]
    simp only [Pi.smul_apply,smul_eq_mul,he]
    split_ifs with h
    · subst k
      simp [hval i,sz]
    · simp
  have c_emb (i : I) (j : G) (x : EuclideanSpace ℂ (n j)) :
      coord i (emb j x)=if h : tag i = j then x ⟨i,h⟩ else 0 := by
    rw [emb_eq,map_sum]
    simp only [map_smul,smul_eq_mul,c_e]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i,h⟩ : n j)]
      · simp
      · intro k _ hki
        have hn : i ≠ k.1 := fun h => hki (Subtype.ext h.symm)
        simp [hn]
      · simp
    · apply Finset.sum_eq_zero
      intro k _
      have hn : i ≠ k.1 := fun h' => h (h' ▸ k.2)
      simp [hn]
  have hP (j : G) (x : EuclideanSpace ℂ (n j)) : P j (emb j x)=x := by
    ext t
    change P j (emb j x) t=x t
    rw [P_eq,c_emb,dif_pos t.2]
  have crossP (j k : G) (hjk : j≠k) (x : EuclideanSpace ℂ (n k)) : P j (emb k x)=0 := by
    ext t
    change P j (emb k x) t=0
    rw [P_eq,c_emb,dif_neg (t.2.trans_ne hjk)]
  have o_e (u : U) (i : I) : C u (ez i)=μ i u • v i := by
    change C u ((sz i)⁻¹ • (e i:B))=_
    rw [map_smul,old,smul_smul]
    rfl
  let J (j : G) : EuclideanSpace ℂ (n j) →ₗᵢ[ℂ] E :=
    { (C u₀).comp (emb j) with
      norm_map' := fun x => by
        change ‖C u₀ (emb j x)‖=‖x‖
        rw [emb_eq,map_sum]
        simp_rw [map_smul,o_e,hμ,one_smul]
        have hnE := squared_norm_orthogonal_finite_sum (fun t : n j => v t.1)
          (fun s t hst => hON.inner_eq_zero (fun hm => hst (Subtype.ext hm))) (fun t => x t)
        have hh : ‖∑ t : n j, x t • v t.1‖^2=‖x‖^2 := by
          rw [hnE,PiLp.norm_sq_eq_of_L2]
          simp only [hON.norm_eq_one,one_pow,mul_one,Complex.sq_norm]
        nlinarith [norm_nonneg (∑ t : n j, x t • v t.1),norm_nonneg x] }
  have hOld (u : U) (j : G) (x : EuclideanSpace ℂ (n j)) :
      C u (emb j x)=j.1 u • J j x := by
    have hj : J j x=C u₀ (emb j x) := rfl
    rw [hj,emb_eq,map_sum,map_sum,Finset.smul_sum]
    simp_rw [map_smul,o_e,hμ,one_smul]
    apply Finset.sum_congr rfl
    intro t _
    have hh : μ t.1=j.1 := congrArg Subtype.val t.2
    rw [hh,smul_smul,smul_smul,mul_comm]
  have h1 (j : G) : j.1 u₀=1 := by
    obtain ⟨i,hi⟩ := j.2
    rw [←hi,hμ]
  have extW (j : G) : j.1 ∉ (⊥ : Submodule ℂ (U →ₗ[ℂ] ℂ)) := by
    rw [Submodule.mem_bot]
    intro h
    have hz := h1 j
    rw [h,LinearMap.zero_apply] at hz
    exact zero_ne_one hz
  have distinct (i j : G) (hij : i≠j) : ¬∃ c : ℂ, i.1=c • j.1 := by
    rintro ⟨c,hc⟩
    have hce := congrArg (fun f : U →ₗ[ℂ] ℂ => f u₀) hc
    change i.1 u₀=c*j.1 u₀ at hce
    rw [h1,h1,mul_one] at hce
    exact hij (Subtype.ext (by simpa [←hce] using hc))
  have hsplit (y : B) : y=R y + ∑ j, emb j (P j y) := by
    have hcoord : (∑ j, emb j (P j y)) = (Qp y:B) := by
      simp_rw [emb_eq,P_eq]
      rw [←Fintype.sum_sigma']
      have H := Equiv.sum_comp (Equiv.sigmaFiberEquiv tag) (fun i => coord i y • ez i)
      rw [show (∑ x : Σ j, n j, coord x.2.1 y • ez x.2.1) = _ from H]
      have hr (i : I) : coord i y • ez i=(e.repr (Qp y) i) • (e i:B) := by
        change (sz i * (e.equivFun (Qp y)) i) • ((sz i)⁻¹ • (e i:B))=_
        rw [smul_smul]
        have hh : sz i * (e.equivFun (Qp y)) i * (sz i)⁻¹=(e.repr (Qp y)) i := by
          rw [mul_comm (sz i),mul_assoc,mul_inv_cancel₀ (hval i),mul_one]
          rfl
        rw [hh]
      simp_rw [hr]
      simpa only [map_sum,map_smul] using congrArg (fun t : Q => Q.subtype t) (e.sum_repr (Qp y))
    rw [hcoord,add_comm]
    exact (Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hQ y).symm
  have H := row_exclusion_external_count_of_core_span C Cp g fullA fullB noRows U
    (⊥ : Submodule ℂ (U →ₗ[ℂ] ℂ)) (fun j : G => j.1) extW distinct n emb P hP crossP J hOld
    R hsplit (fun u _ y => mem_zeroFiber.mp (V.linearProjOfIsCompl Q hQ.symm y).2 u u.2) d dimE
  rw [finrank_bot,zero_add] at H
  omega

#print axioms row_exclusion_old_pure_basis_first_dimension_le_surplus

theorem row_exclusion_zero_surplus_old_first_dimension_le_surplus
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C₀ a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C₀ a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C₀ a b=0) → b=0)
    (U : Submodule ℂ A) (hSurp : surplus C₀ U=0)
    (noRows : NoMatchedProductRow (fun a b => C₀ a b) (fun a b => Cp a b))
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d) :
    Module.finrank ℂ U ≤ d := by
  classical
  let V := zeroFiber C₀ U
  obtain ⟨Q,hQ⟩ := Submodule.exists_isCompl V
  have hQV := hQ.symm
  have hQdim : Module.finrank ℂ Q = localRankB C₀ U := by
    have H := Submodule.finrank_add_eq_of_isCompl hQ
    change Module.finrank ℂ V+Module.finrank ℂ Q=Module.finrank ℂ B at H
    change Module.finrank ℂ Q=Module.finrank ℂ B-Module.finrank ℂ V
    omega
  let P := Q.linearProjOfIsCompl V hQV
  let R := V.linearProjOfIsCompl Q hQ
  have heq (y : B) : (P y:B)+(R y:B)=y :=
    Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hQV y
  let D : U →ₗ[ℂ] Q →ₗ[ℂ] E := (LinearMap.domRestrict' Q).comp (C₀.comp U.subtype)
  let Dp (x : U) (y : Q) : E' := Cp x y
  have dg : CrossGram (fun x y => D x y) Dp := fun x z y w => g x z y w
  have hfull (y : Q) (hy : ∀ x, D x y=0) : y=0 := by
    have hyV : (y:B) ∈ V := mem_zeroFiber.mpr fun x hx => hy ⟨x,hx⟩
    exact Subtype.ext (Submodule.disjoint_def.mp hQV.disjoint _ y.2 hyV)
  have hImage : gramSpan D ⊤ ⊤=gramSpan C₀ U ⊤ := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,_,y,_,rfl⟩
      exact Submodule.subset_span ⟨x,x.2,y,Submodule.mem_top,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,_,rfl⟩
      have hz : C₀ x (R y)=0 := mem_zeroFiber.mp (R y).2 x hx
      rw [←heq y,map_add,hz,add_zero]
      exact Submodule.subset_span ⟨⟨x,hx⟩,Submodule.mem_top,P y,Submodule.mem_top,rfl⟩
  have hDim : Module.finrank ℂ (gramSpan D ⊤ ⊤)=Module.finrank ℂ Q := by
    rw [hImage,hQdim]
    have hl := local_rank_le_gram_rank (compressed_local_rank_bound_from_crossgram C₀ _ g) U
    unfold surplus at hSurp
    omega
  obtain ⟨e,v,l,hON,hl,hOld⟩ :=
    full_second_rank_equality_has_actual_orthonormal_product_basis D Dp dg hfull hDim
  let n := Module.finrank ℂ Q
  have hOld' (u : U) (j : Fin n) : C₀ u (e j)=l j u • v j := hOld j u
  have H := row_exclusion_old_pure_basis_first_dimension_le_surplus C₀ Cp g fullA fullB
    noRows U Q hQV e l v hON hl hOld' d dimE
  simpa only [hSurp,add_zero] using H

#print axioms row_exclusion_zero_surplus_old_first_dimension_le_surplus

theorem row_exclusion_first_dimension_le_three_surplus
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (noRows : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d) :
    Module.finrank ℂ A ≤ 3*d := by
  let P (m s : ℕ) : Prop := ∃ U : Submodule ℂ A, Module.finrank ℂ U=m ∧ surplus C U=s
  have stop (m : ℕ) (hm : P m 0) : m≤d := by
    obtain ⟨U,rfl,hU⟩ := hm
    exact row_exclusion_zero_surplus_old_first_dimension_le_surplus C Cp g fullA fullB
      U hU noRows d dimE
  have step (m s : ℕ) (hm : P m s) (hs : 0<s) :
      ∃ m' s', P m' s' ∧ CompressionStep m s m' s' := by
    obtain ⟨U,rfl,rfl⟩ := hm
    obtain ⟨V,_,hV⟩ := actual_positive_surplus_step_on_first_subspace C _ g U hs
    exact ⟨_,_,⟨V,rfl,rfl⟩,hV⟩
  have H := descent_bound (P:=P) d stop step (Module.finrank ℂ A) (surplus C ⊤) ⟨⊤,finrank_top ℂ A,rfl⟩
  have hV : zeroFiber C ⊤=⊥ := by
    refine le_antisymm ?_ bot_le
    intro b hb
    rw [Submodule.mem_bot]
    exact fullB b fun a => mem_zeroFiber.mp hb a (Submodule.mem_top)
  have hS : surplus C ⊤ ≤ d := by
    unfold surplus localRankB
    rw [hV,finrank_bot,Nat.sub_zero]
    have hdim := Submodule.finrank_le (gramSpan C ⊤ ⊤)
    omega
  omega

#print axioms row_exclusion_first_dimension_le_three_surplus

theorem row_exclusion_three_surplus_saturation_has_every_old_level
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (noRows : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (sat : Module.finrank ℂ A=3*d) :
    ∀ t≤d, ∃ U : Submodule ℂ A, Module.finrank ℂ U=d+2*t ∧ surplus C U=t := by
  let P (m s : ℕ) : Prop := ∃ U : Submodule ℂ A, Module.finrank ℂ U=m ∧ surplus C U=s
  have stop (m : ℕ) (hm : P m 0) : m≤d := by
    obtain ⟨U,rfl,hU⟩ := hm
    exact row_exclusion_zero_surplus_old_first_dimension_le_surplus C Cp g fullA fullB
      U hU noRows d dimE
  have step (m s : ℕ) (hm : P m s) (hs : 0<s) :
      ∃ m' s', P m' s' ∧ CompressionStep m s m' s' := by
    obtain ⟨U,rfl,rfl⟩ := hm
    obtain ⟨V,_,hV⟩ := actual_positive_surplus_step_on_first_subspace C _ g U hs
    exact ⟨_,_,⟨V,rfl,rfl⟩,hV⟩
  have H := descent_bound (P:=P) d stop step (Module.finrank ℂ A) (surplus C ⊤) ⟨⊤,finrank_top ℂ A,rfl⟩
  have hV : zeroFiber C ⊤=⊥ := by
    refine le_antisymm ?_ bot_le
    intro b hb
    rw [Submodule.mem_bot]
    exact fullB b fun a => mem_zeroFiber.mp hb a (Submodule.mem_top)
  have hS : surplus C ⊤ ≤ d := by
    unfold surplus localRankB
    rw [hV,finrank_bot,Nat.sub_zero]
    have hdim := Submodule.finrank_le (gramSpan C ⊤ ⊤)
    omega
  have hsd : surplus C ⊤=d := by omega
  have hTop : P (d+2*d) d := ⟨⊤,by rw [finrank_top,sat]; omega,hsd⟩
  exact edge_equality_all_surpluses stop step d hTop

#print axioms row_exclusion_three_surplus_saturation_has_every_old_level
/-- Literal matrix range formulation of the edge condition. -/
def LiteralPPTEdge {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ) : Prop :=
  ∀ (l : I → ℂ) (r : J → ℂ),
    (fun ij : I×J => l ij.1*r ij.2)≠0 →
    (fun ij : I×J => l ij.1*r ij.2) ∈ LinearMap.range X.mulVecLin →
    (fun ij : I×J => star (l ij.1)*r ij.2) ∉ LinearMap.range (partialFirst X).mulVecLin

/-- The manuscript's edge hypothesis directly excludes the matched
row used in the external count. Both literal ranges are proved. -/
theorem literal_ppt_edge_excludes_matched_product_rows
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (a : Basis I ℂ A) (b : Basis J ℂ B) (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (edge : LiteralPPTEdge X) :
    NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b) := by
  classical
  intro u up l r hu hup he row rowp
  obtain ⟨x,y,hxy⟩ := he
  obtain ⟨i,hi⟩ : ∃ i : I, l (a i)≠0 := by
    by_contra! hz
    have hh : l=0 := a.ext fun i => by simpa only [LinearMap.zero_apply] using hz i
    exact hxy (by rw [hh,LinearMap.zero_apply,zero_mul])
  obtain ⟨j,hj⟩ : ∃ j : J, r (b j)≠0 := by
    by_contra! hz
    have hh : r=0 := b.ext fun j => by simpa only [LinearMap.zero_apply] using hz j
    exact hxy (by rw [hh,LinearMap.zero_apply,mul_zero])
  have hXp : partialFirst X=actualGramMatrix (fun p : I×J => Cp (a p.1) (b p.2)) := by
    rw [hX]
    ext i j
    exact (g (a i.1) (a j.1) (b i.2) (b j.2)).symm
  obtain ⟨hN,hM⟩ := abstract_product_row_forces_product_in_range
    (fun i j => C (a i) (b j)) X hX u hu (fun i => l (a i)) (fun j => r (b j))
    (fun i j => row (a i) (b j)) ⟨i,j,mul_ne_zero hi hj⟩
  obtain ⟨_,hMp⟩ := abstract_product_row_forces_product_in_range
    (fun i j => Cp (a i) (b j)) (partialFirst X) hXp up hup
    (fun i => star (l (a i))) (fun j => r (b j)) (fun i j => rowp (a i) (b j))
    ⟨i,j,mul_ne_zero (by simpa only [star_ne_zero] using hi) hj⟩
  exact edge (fun i => star (l (a i))) (fun j => star (r (b j))) hN hM hMp

#print axioms literal_ppt_edge_excludes_matched_product_rows
theorem row_exclusion_has_no_rank_one_second_slice
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C₀ a b) Cp)
    (fullB : ∀ b, (∀ a, C₀ a b=0) → b=0)
    (b₀ : B) (hb₀ : b₀≠0)
    (hrank : Module.finrank ℂ (LinearMap.range (C₀.flip b₀))=1)
    (noRows : NoMatchedProductRow (fun a b => C₀ a b) Cp) :
    False := by
  classical
  let T := C₀.flip b₀
  have hA : ∃ a : A, T a ≠ 0 := by
    by_contra! h
    exact hb₀ (fullB b₀ h)
  obtain ⟨a₀,ha₀⟩ := hA
  let v := T a₀
  have hv : v ≠ 0 := ha₀
  let v₀ : LinearMap.range T := ⟨v,⟨a₀,rfl⟩⟩
  have hv₀ : v₀ ≠ 0 := fun h => hv (congrArg Subtype.val h)
  have hv' (a : A) : ∃ c : ℂ, c • v=T a := by
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' v₀ hv₀).mp hrank
      (⟨T a,⟨a,rfl⟩⟩ : LinearMap.range T)
    exact ⟨c,congrArg Subtype.val hc⟩
  let l : A →ₗ[ℂ] ℂ := (inner (𝕜:=ℂ) v v)⁻¹ • ((innerSL ℂ v).toLinearMap.comp T)
  have hvv : inner (𝕜:=ℂ) v v ≠ 0 := fun h => hv (inner_self_eq_zero.mp h)
  have hl₀ : l a₀=1 := by change (inner (𝕜:=ℂ) v v)⁻¹*inner (𝕜:=ℂ) v v=1; exact inv_mul_cancel₀ hvv
  have hrow (a : A) : C₀ a b₀=l a • C₀ a₀ b₀ := by
    obtain ⟨c,hc⟩ := hv' a
    have heq : l a=c := by
      change (inner (𝕜:=ℂ) v v)⁻¹ * inner (𝕜:=ℂ) v (T a)=c
      rw [←hc,inner_smul_right,mul_comm c,←mul_assoc,inv_mul_cancel₀ hvv,one_mul]
    change T a=l a • v
    rw [heq,hc]
  obtain ⟨cs,cm⟩ := primed_sub_and_conj_smul_of_crossgram C₀ Cp g
  obtain ⟨u,up,r,hu,hup,hr,ro,rp,res⟩ :=
    rank_one_second_slice_gives_matched_product_rows C₀ Cp g cs cm a₀ b₀ l hl₀ hv hrow
  let rr : B →ₗ[ℂ] ℂ := (innerSL ℂ u).toLinearMap.comp (C₀ a₀)
  have hrr (b : B) : rr b = r b := by
    change inner (𝕜:=ℂ) u (C₀ a₀ b)=r b
    rw [ro,hl₀,one_mul]
  exact noRows u up l rr hu hup ⟨a₀,b₀,by rw [hl₀,hrr,one_mul]; exact hr⟩
    (fun a b => (ro a b).trans (congrArg (fun z => l a*z) (hrr b).symm))
    (fun a b => (rp a b).trans (congrArg (fun z => star (l a)*z) (hrr b).symm))

#print axioms row_exclusion_has_no_rank_one_second_slice

/-- Equality at surplus one already forces literal product-free range.
A single product row deletion would create a two-dimensional old
zero-surplus space, contradicting the actual edge class count. -/
theorem literal_ppt_edge_surplus_one_saturated_has_product_free_range
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (a : Basis I ℂ A) (b : Basis J ℂ B) (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (edge : LiteralPPTEdge X)
    (ha : 3 ≤ Module.finrank ℂ A)
    (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (x : I → ℂ) (y : J → ℂ)
    (hn : (fun ij : I×J => x ij.1*y ij.2)≠0) :
    (fun ij : I×J => x ij.1*y ij.2) ∉ LinearMap.range X.mulVecLin := by
  classical
  intro hr
  have noRows := literal_ppt_edge_excludes_matched_product_rows C Cp g a b X hX edge
  have hV : zeroFiber C ⊤=⊥ := by
    refine le_antisymm ?_ bot_le
    intro b hb
    rw [Submodule.mem_bot]
    exact fullB b fun a => mem_zeroFiber.mp hb a Submodule.mem_top
  have hs : surplus C ⊤ ≤ 1 := by
    unfold surplus localRankB
    rw [hV,finrank_bot,Nat.sub_zero]
    have H := Submodule.finrank_le (gramSpan C ⊤ ⊤)
    omega
  let U : Submodule ℂ A := ⊤
  let e := a.map Submodule.topEquiv.symm
  have he (i : I) : (e i:A)=a i := rfl
  have hrr : (fun ij : I×J => x ij.1*y ij.2) ∈
      LinearMap.range (actualGramMatrix (fun ij : I×J => C (e ij.1) (b ij.2))).mulVecLin := by
    simpa only [he,←hX] using hr
  have htwo (z : B) (hz : z≠0) :
      2 ≤ Module.finrank ℂ (LinearMap.range ((C.comp U.subtype).flip z)) := by
    have hrange : LinearMap.range ((C.comp U.subtype).flip z)=LinearMap.range (C.flip z) := by
      ext v
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨(u:A),rfl⟩
      · rintro ⟨u,rfl⟩
        exact ⟨⟨u,Submodule.mem_top⟩,rfl⟩
    rw [hrange]
    by_contra! h
    by_cases hzrank : Module.finrank ℂ (LinearMap.range (C.flip z))=0
    · have H := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hzrank)
      exact hz (fullB z fun a => DFunLike.congr_fun H a)
    · exact row_exclusion_has_no_rank_one_second_slice C (fun a b => Cp a b) g fullB
        z hz (by omega) noRows
  obtain ⟨W,_,hW,_,_,hsW⟩ :=
    product_in_compression_range_exact_dimension_surplus_step C (fun a b => Cp a b) g U e b x y hn hrr htwo
  change surplus C W+1≤surplus C ⊤ at hsW
  have hw0 : surplus C W=0 := by omega
  have stop := row_exclusion_zero_surplus_old_first_dimension_le_surplus C Cp g fullA fullB W hw0 noRows 1 hE
  change Module.finrank ℂ W+1=Module.finrank ℂ (⊤ : Submodule ℂ A) at hW
  rw [finrank_top] at hW
  omega

#print axioms literal_ppt_edge_surplus_one_saturated_has_product_free_range

end PPTRank
