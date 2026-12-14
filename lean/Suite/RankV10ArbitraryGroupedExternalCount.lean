import Suite.RankV10ActualNormalizedExternalAssembly
import Suite.RankExternalDeficit
import Suite.RankV10PrimedAntilinear
open scoped Matrix ComplexOrder InnerProductSpace BigOperators
namespace PPTRank
set_option maxHeartbeats 4000000

/-- The primed copy of a normalized old pure group, including its
isometric embedding, comes from the actual crossed equations. -/
theorem normalized_old_pure_group_has_primed_isometry
    {A B E E' n : Type*} [Fintype n]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (l : U →ₗ[ℂ] ℂ)
    (emb : EuclideanSpace ℂ n →ₗ[ℂ] B)
    (J : EuclideanSpace ℂ n →ₗᵢ[ℂ] E)
    (old : ∀ (u : U) x, C u (emb x)=l u • J x)
    (u₀ : U) (hu₀ : l u₀=1) :
    ∃ Jp : EuclideanSpace ℂ n →ₗᵢ[ℂ] E',
      ∀ (u : U) x, Cp u (emb x)=star (l u) • Jp x := by
  let Jp : EuclideanSpace ℂ n →ₗᵢ[ℂ] E' :=
    { (Cp u₀).comp emb with
      norm_map' := fun x => by
        have hh := g u₀ u₀ (emb x) (emb x)
        change ⟪Cp u₀ (emb x),Cp u₀ (emb x)⟫_ℂ=⟪C u₀ (emb x),C u₀ (emb x)⟫_ℂ at hh
        rw [old,hu₀,one_smul,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
          LinearIsometry.norm_map] at hh
        change ‖Cp u₀ (emb x)‖=‖x‖
        have hreal : ‖Cp u₀ (emb x)‖^2=‖x‖^2 := by exact_mod_cast hh
        nlinarith [norm_nonneg (Cp u₀ (emb x)),norm_nonneg x] }
  refine ⟨Jp,?_⟩
  intro u x
  obtain ⟨hsub,hsmul⟩ := primed_sub_and_conj_smul_of_crossgram C (fun a b => Cp a b) g
  have hzero : C ((u:A)-l u • (u₀:A)) (emb x)=0 := by
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,old u,old u₀,hu₀,one_smul,sub_self]
  have hp := (paired_zeros g _ _).mp hzero
  rw [hsub,hsmul] at hp
  exact sub_eq_zero.mp hp

#print axioms normalized_old_pure_group_has_primed_isometry

/-- One actual normalized external summand. The left inverse and killing
condition are exactly the external coordinate split and separation from the
other old columns, without projection or commutator hypotheses. -/
theorem normalized_group_whole_old_projections
    {A B E E' n K : Type*} [Fintype n] [DecidableEq n]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (l : U →ₗ[ℂ] ℂ)
    (emb : EuclideanSpace ℂ n →ₗ[ℂ] B) (P : B →ₗ[ℂ] EuclideanSpace ℂ n)
    (hP : ∀ x, P (emb x)=x)
    (J : EuclideanSpace ℂ n →ₗᵢ[ℂ] E) (Jp : EuclideanSpace ℂ n →ₗᵢ[ℂ] E')
    (old : ∀ (u : U) x, C u (emb x)=l u • J x)
    (oldp : ∀ (u : U) x, Cp u (emb x)=star (l u) • Jp x)
    (u₀ : U) (hu₀ : l u₀=1)
    (gen : K → B)
    (cover : ∀ b, b-emb (P b) ∈ Submodule.span ℂ (Set.range gen))
    (sep : ∀ k, ∃ u : U, l u=1 ∧ C u (gen k)=0) :
    let S := gramSpan C U ⊤
    let Sp := primedOldSpan (fun a b => Cp a b) U
    ∃ M : A →ₗ[ℂ] Matrix n n ℂ, M u₀=1 ∧
      (∀ a b v, ⟪J v,C a b⟫_ℂ=⟪v,Matrix.toEuclideanLin (M a) (P b)⟫_ℂ) ∧
      (∀ a b v, ⟪Jp v,Cp a b⟫_ℂ=⟪v,Matrix.toEuclideanLin (M a)ᴴ (P b)⟫_ℂ) ∧
      (∀ a x, S.orthogonalProjectionFn (C a (emb x))=J (Matrix.toEuclideanLin (M a) x)) ∧
      (∀ a x, Sp.orthogonalProjectionFn (Cp a (emb x))=Jp (Matrix.toEuclideanLin (M a)ᴴ x)) := by
  classical
  let S := gramSpan C U ⊤
  let Sp := primedOldSpan (fun a b => Cp a b) U
  let c (b : B) := b-emb (P b)
  let L : A →ₗ[ℂ] EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n :=
    (LinearMap.llcomp ℂ _ _ _ J.toLinearMap.adjoint).comp
      ((LinearMap.llcomp ℂ _ _ _).flip emb |>.comp C)
  have hL (a : A) (x : EuclideanSpace ℂ n) : L a x=J.toLinearMap.adjoint (C a (emb x)) := rfl
  let M := (Matrix.toEuclideanLin (𝕜:=ℂ) (m:=n) (n:=n)).symm.toLinearMap.comp L
  have hM (a : A) : Matrix.toEuclideanLin (M a)=L a :=
    LinearEquiv.apply_symm_apply Matrix.toEuclideanLin _
  have base (x : EuclideanSpace ℂ n) : C u₀ (emb x)=J x := by rw [old,hu₀,one_smul]
  have basep (x : EuclideanSpace ℂ n) : Cp u₀ (emb x)=Jp x := by rw [oldp,hu₀,star_one,one_smul]
  have forward' (a : A) (x : EuclideanSpace ℂ n) (b : B)
      (hb : b ∈ Submodule.span ℂ (Set.range gen)) :
      ⟪J x,C a b⟫_ℂ=0 ∧ ⟪Cp a b,Jp x⟫_ℂ=0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨k,rfl⟩
      obtain ⟨u,hu,hz⟩ := sep k
      exact (mixed_equations_external_isolation g (fun u : U => (u:A)) l emb
        (fun _ : Unit => gen k) J Jp old oldp u hu (fun _ => hz)).1 a x ()
    · simp
    · intro y z _ _ hy hz
      simp [map_add,inner_add_right,inner_add_left,hy,hz]
    · intro t y _ hy
      simp [map_smul,inner_smul_right,inner_smul_left,hy]
  have forward (a : A) (x : EuclideanSpace ℂ n) (b : B) := forward' a x (c b) (cover b)
  have back (a : A) (u : U) (x : EuclideanSpace ℂ n) (b : B) :
      ⟪C u (c b),C a (emb x)⟫_ℂ=0 ∧ ⟪Cp a (emb x),Cp u (c b)⟫_ℂ=0 := by
    constructor
    · have hh := g a u (c b) (emb x)
      change ⟪Cp a (c b),Cp u (emb x)⟫_ℂ=⟪C u (c b),C a (emb x)⟫_ℂ at hh
      rw [oldp,inner_smul_right,(forward a x b).2,mul_zero] at hh
      exact hh.symm
    · have hh := g a u (emb x) (c b)
      change ⟪Cp a (emb x),Cp u (c b)⟫_ℂ=⟪C u (emb x),C a (c b)⟫_ℂ at hh
      rw [old,inner_smul_left,(forward a x b).1,mul_zero] at hh
      exact hh
  have pL (a : A) (x v : EuclideanSpace ℂ n) :
      ⟪v,Matrix.toEuclideanLin (M a)ᴴ x⟫_ℂ=⟪Jp v,Cp a (emb x)⟫_ℂ := by
    rw [external_matrix_adjoint_action_inner,Matrix.conjTranspose_conjTranspose,hM,hL,LinearMap.adjoint_inner_left]
    change ⟪C a (emb v),J x⟫_ℂ=⟪Jp v,Cp a (emb x)⟫_ℂ
    have H := congrArg (star : ℂ → ℂ) (g a u₀ (emb x) (emb v))
    change star ⟪Cp a (emb x),Cp u₀ (emb v)⟫_ℂ =
      star ⟪C u₀ (emb x),C a (emb v)⟫_ℂ at H
    rw [base,basep] at H
    simpa only [← starRingEnd_apply,inner_conj_symm] using H.symm
  have oL (a : A) (x v : EuclideanSpace ℂ n) :
      ⟪v,Matrix.toEuclideanLin (M a) x⟫_ℂ=⟪J v,C a (emb x)⟫_ℂ := by
    rw [hM,hL,LinearMap.adjoint_inner_right]
    rfl
  refine ⟨M,?_,?_,?_,?_,?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [hM]
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro v
    have hi : Matrix.toEuclideanLin (1:Matrix n n ℂ) x=x := by simp [Matrix.toEuclideanLin_apply]
    rw [hi,←hM,oL,base,LinearIsometry.inner_map_map]
  · intro a b v
    have hb : b=c b+emb (P b) := (sub_add_cancel _ _).symm
    calc
      ⟪J v,C a b⟫_ℂ = ⟪J v,C a (c b+emb (P b))⟫_ℂ := congrArg (fun t => ⟪J v,C a t⟫_ℂ) hb
      _ = _ := by rw [map_add,inner_add_right,(forward a v b).1,zero_add,←oL]
  · intro a b v
    have hb : b=c b+emb (P b) := (sub_add_cancel _ _).symm
    have hf : ⟪Jp v,Cp a (c b)⟫_ℂ=0 := by
      rw [←inner_conj_symm,(forward a v b).2,map_zero]
    calc
      ⟪Jp v,Cp a b⟫_ℂ = ⟪Jp v,Cp a (c b+emb (P b))⟫_ℂ := congrArg (fun t => ⟪Jp v,Cp a t⟫_ℂ) hb
      _ = _ := by rw [map_add,inner_add_right,hf,zero_add,←pL]
  · intro a x
    let y := Matrix.toEuclideanLin (M a) x
    have hj (z : EuclideanSpace ℂ n) : J z ∈ S := by
      rw [←base]
      exact Submodule.subset_span ⟨u₀,u₀.2,emb z,Submodule.mem_top,rfl⟩
    apply Submodule.eq_orthogonalProjectionFn_of_mem_of_inner_eq_zero (hj y)
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨u,hu,b,_,rfl⟩
      let w : U := ⟨u,hu⟩
      have hb : C u b=C u (c b)+l w • J (P b) := by
        calc
          C u b = C u (c b+emb (P b)) := congrArg (C u) (sub_add_cancel _ _).symm
          _ = _ := by rw [map_add,old w]
      have hy : ⟪J (P b),C a (emb x)-J y⟫_ℂ=0 := by
        rw [inner_sub_right,LinearIsometry.inner_map_map,←oL,sub_self]
      have hu0 : ⟪C u (c b),C a (emb x)-J y⟫_ℂ=0 := by
        rw [inner_sub_right,(back a w x b).1]
        have hh := (back (u₀:A) w y b).1
        rw [base] at hh
        rw [hh,sub_self]
      rw [←inner_conj_symm,hb,inner_add_left,inner_smul_left,hu0,hy,mul_zero,add_zero,map_zero]
    · simp
    · intro v w _ _ hv hw
      simp [inner_add_right,hv,hw]
    · intro k v _ hv
      simp [inner_smul_right,hv]
  · intro a x
    let y := Matrix.toEuclideanLin (M a)ᴴ x
    have hj (z : EuclideanSpace ℂ n) : Jp z ∈ Sp := by
      rw [←basep]
      exact Submodule.subset_span ⟨u₀,u₀.2,emb z,rfl⟩
    apply Submodule.eq_orthogonalProjectionFn_of_mem_of_inner_eq_zero (hj y)
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨u,hu,b,rfl⟩
      let w : U := ⟨u,hu⟩
      have hb : Cp u b=Cp u (c b)+star (l w) • Jp (P b) := by
        calc
          Cp u b = Cp u (c b+emb (P b)) := congrArg (Cp u) (sub_add_cancel _ _).symm
          _ = _ := by rw [map_add,oldp w]
      have hy : ⟪Cp a (emb x)-Jp y,Jp (P b)⟫_ℂ=0 := by
        rw [←inner_conj_symm,inner_sub_right,LinearIsometry.inner_map_map,←pL,sub_self,map_zero]
      have hu0 : ⟪Cp a (emb x)-Jp y,Cp u (c b)⟫_ℂ=0 := by
        rw [inner_sub_left,(back a w x b).2]
        have hh := (back (u₀:A) w y b).2
        rw [basep] at hh
        rw [hh,sub_self]
      change ⟪Cp a (emb x)-Jp y,Cp u b⟫_ℂ=0
      rw [hb,inner_add_right,inner_smul_right,hu0,hy,mul_zero,add_zero]
    · simp
    · intro v w _ _ hv hw
      simp [inner_add_right,hv,hw]
    · intro k v _ hv
      simp [inner_smul_right,hv]

#print axioms normalized_group_whole_old_projections

/-- Rank manuscript external budget for any finite family of proportional
classes, with no linear-independence requirement on their first characters.
Second coordinates and their complementary generators are the only
decomposition data. All projected signs and cross terms are derived. -/
theorem literal_extreme_grouped_external_count
    {A B E E' I₀ J₀ ι : Type} [Fintype I₀] [Fintype J₀] [Fintype ι]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀ => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • X)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range X.mulVecLin))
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
    literal_extreme_normalized_external_matrix_has_nonnormal_direction (E:=E) (E':=E') (n:=n i)
    C Cp g a b X hX extreme hRank (J i) (Jp i) (P i) (fun x => ⟨emb i x,hP i x⟩)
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

#print axioms literal_extreme_grouped_external_count

/-- Exact two-sided count from an old second-coordinate split into external
proportional classes and the remaining part. The remainder contains both
the cores and all pure directions whose character belongs to the core span.
The only external separation requirements are outside the core span and
pairwise nonproportional, not joint independence. -/
theorem literal_extreme_external_count_of_core_span
    {A B E E' I₀ J₀ ι : Type} [Fintype I₀] [Fintype J₀] [Fintype ι]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (fullB : ∀ b, (∀ a, C a b=0) → b=0)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀ => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • X)
    (hRank : 2 ≤ Module.finrank ℂ (LinearMap.range X.mulVecLin))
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
    exact literal_extreme_grouped_external_count C Cp g fullB a b X hX extreme hRank U l n K
      emb P hP crossP J Jp old (fun u i => oldp i u) u₀ hu₀ gen cover sep d dimE

#print axioms literal_extreme_external_count_of_core_span

end PPTRank
