import Suite.RankV10OriginalThreeD
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000

private theorem true_orthogonal_projection_inner_split {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (S : Submodule ℂ V) (x y : V) :
    ⟪S.orthogonalProjection x,S.orthogonalProjection y⟫_ℂ+
    ⟪x-S.orthogonalProjectionFn x,y-S.orthogonalProjectionFn y⟫_ℂ = ⟪x,y⟫_ℂ := by
  have ho₁ := (Submodule.mem_orthogonal S _).mp (Submodule.sub_orthogonalProjection_mem_orthogonal x)
    (S.orthogonalProjectionFn y) (S.orthogonalProjectionFn_mem y)
  have ho₂ := (Submodule.mem_orthogonal S _).mp (Submodule.sub_orthogonalProjection_mem_orthogonal y)
    (S.orthogonalProjectionFn x) (S.orthogonalProjectionFn_mem x)
  change ⟪S.orthogonalProjectionFn y,x-S.orthogonalProjectionFn x⟫_ℂ=0 at ho₁
  change ⟪S.orthogonalProjectionFn x,y-S.orthogonalProjectionFn y⟫_ℂ=0 at ho₂
  have h1 : ⟪x-S.orthogonalProjectionFn x,S.orthogonalProjectionFn y⟫_ℂ=0 := by
    rw [←inner_conj_symm]
    change (starRingEnd ℂ) ⟪S.orthogonalProjectionFn y,x-S.orthogonalProjectionFn x⟫_ℂ=0
    rw [ho₁,map_zero]
  have hx : S.orthogonalProjectionFn x+(x-S.orthogonalProjectionFn x)=x := by abel
  have hy : S.orthogonalProjectionFn y+(y-S.orthogonalProjectionFn y)=y := by abel
  change ⟪S.orthogonalProjectionFn x,S.orthogonalProjectionFn y⟫_ℂ+
      ⟪x-S.orthogonalProjectionFn x,y-S.orthogonalProjectionFn y⟫_ℂ=⟪x,y⟫_ℂ
  calc
    _ = ⟪S.orthogonalProjectionFn x+(x-S.orthogonalProjectionFn x),
          S.orthogonalProjectionFn y+(y-S.orthogonalProjectionFn y)⟫_ℂ := by
      rw [inner_add_left,inner_add_right,inner_add_right,h1,ho₂,zero_add,add_zero]
    _ = _ := by rw [hx,hy]


/-- Literal Gram decomposition from two true orthogonal projections:
if the retained Gram coordinates obey the crossed identity, so do
the complementary rows, and both summands are actual PPT matrices. -/
theorem crossed_projected_gram_gives_literal_ppt_decomposition
    {I J E E' : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : I → J → E) (Cp : I → J → E') (g : CrossGram C Cp)
    (S : Submodule ℂ E) (Sp : Submodule ℂ E')
    (retained : CrossGram (fun i j => S.orthogonalProjection (C i j))
      (fun i j => Sp.orthogonalProjection (Cp i j))) :
    let X := actualGramMatrix (fun p : I×J => C p.1 p.2)
    let Y := actualGramMatrix (fun p : I×J => S.orthogonalProjection (C p.1 p.2))
    let Z := actualGramMatrix (fun p : I×J => C p.1 p.2-S.orthogonalProjectionFn (C p.1 p.2))
    Y+Z=X ∧ Y.PosSemidef ∧ (partialFirst Y).PosSemidef ∧
      Z.PosSemidef ∧ (partialFirst Z).PosSemidef := by
  let D (i : I) (j : J) := S.orthogonalProjection (C i j)
  let Dp (i : I) (j : J) := Sp.orthogonalProjection (Cp i j)
  let R (i : I) (j : J) := C i j-S.orthogonalProjectionFn (C i j)
  let Rp (i : I) (j : J) := Cp i j-Sp.orthogonalProjectionFn (Cp i j)
  have gres : CrossGram R Rp := by
    intro i k j l
    have h1 := true_orthogonal_projection_inner_split S (C k j) (C i l)
    have h2 := true_orthogonal_projection_inner_split Sp (Cp i j) (Cp k l)
    rw [g,←h1,retained] at h2
    exact add_left_cancel h2
  let Y := actualGramMatrix (fun p : I×J => D p.1 p.2)
  let Yp := actualGramMatrix (fun p : I×J => Dp p.1 p.2)
  let Z := actualGramMatrix (fun p : I×J => R p.1 p.2)
  let Zp := actualGramMatrix (fun p : I×J => Rp p.1 p.2)
  have hY : partialFirst Y=Yp := by
    ext i j
    exact (retained i.1 j.1 i.2 j.2).symm
  have hZ : partialFirst Z=Zp := by
    ext i j
    exact (gres i.1 j.1 i.2 j.2).symm
  refine ⟨?_,actualGramMatrix_psd _,hY.symm ▸ actualGramMatrix_psd _,
    actualGramMatrix_psd _,hZ.symm ▸ actualGramMatrix_psd _⟩
  ext i j
  exact true_orthogonal_projection_inner_split S (C i.1 i.2) (C j.1 j.2)

#print axioms crossed_projected_gram_gives_literal_ppt_decomposition

private theorem actual_gram_norm_quadratic
    {K E : Type*} [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : K → E) (x : K → ℂ) :
    star x ⬝ᵥ (actualGramMatrix F *ᵥ x)=⟪∑ i, x i • F i,∑ i, x i • F i⟫_ℂ := by
  classical
  simp only [actualGramMatrix,Matrix.mulVec,dotProduct,sum_inner,inner_sum,inner_smul_left,
    inner_smul_right,starRingEnd_apply,Matrix.of_apply,Pi.star_apply,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A nonzero retained crossed Gram summand cannot be proportional to
the original operator when some coefficient column is lost under the
projection but had nonzero original image. In particular, an old core
which vanishes on a new nonzero full-support direction excludes
extremality even without proving residual separation. -/
theorem nonextreme_of_nonzero_retained_gram_with_lost_column
    {I J E E' : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : I → J → E) (Cp : I → J → E') (g : CrossGram C Cp)
    (S : Submodule ℂ E) (Sp : Submodule ℂ E')
    (retained : CrossGram (fun i j => S.orthogonalProjection (C i j))
      (fun i j => Sp.orthogonalProjection (Cp i j)))
    (some : ∃ i j, S.orthogonalProjection (C i j)≠0)
    (x : I×J → ℂ) (lost : S.orthogonalProjection (∑ i, x i • C i.1 i.2)=0)
    (survives : (∑ i, x i • C i.1 i.2)≠0)
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C p.1 p.2))
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0≤r ∧ Y=(r:ℂ) • X) :
    False := by
  classical
  let Y := actualGramMatrix (fun p : I×J => S.orthogonalProjection (C p.1 p.2))
  let Z := actualGramMatrix (fun p : I×J => C p.1 p.2-S.orthogonalProjectionFn (C p.1 p.2))
  obtain ⟨hv,hY,hYp,hZ,hZp⟩ := crossed_projected_gram_gives_literal_ppt_decomposition C Cp g S Sp retained
  obtain ⟨r,_,hr⟩ := extreme Y Z (hv.trans hX.symm) hY hYp hZ hZp
  have hr0 : (r:ℂ)≠0 := by
    intro H
    obtain ⟨i,j,h⟩ := some
    have hh := congrArg (fun X : Matrix (I×J) (I×J) ℂ => X (i,j) (i,j)) hr
    change ⟪S.orthogonalProjection (C i j),S.orthogonalProjection (C i j)⟫_ℂ =
      (r:ℂ)*X (i,j) (i,j) at hh
    rw [H,zero_mul] at hh
    exact h ((@inner_self_eq_zero ℂ _ _ _ _).mp hh)
  have hLost : (∑ i, x i • S.orthogonalProjection (C i.1 i.2))=0 := by
    simpa only [map_sum,map_smul] using lost
  have hqy := actual_gram_norm_quadratic (fun p : I×J => S.orthogonalProjection (C p.1 p.2)) x
  change star x ⬝ᵥ (Y *ᵥ x)=_ at hqy
  rw [hLost,inner_zero_left,hr] at hqy
  have hs : star x ⬝ᵥ (((r:ℂ) • X) *ᵥ x)=(r:ℂ)*(star x ⬝ᵥ (X *ᵥ x)) := by
    simp only [Matrix.mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs] at hqy
  have hq := (mul_eq_zero.mp hqy).resolve_left hr0
  rw [hX,actual_gram_norm_quadratic] at hq
  exact survives ((@inner_self_eq_zero ℂ _ _ _ _).mp hq)

#print axioms nonextreme_of_nonzero_retained_gram_with_lost_column

private theorem gram_columns_linear_product_expansion
    {A B E I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (a : Basis I ℂ A) (b : Basis J ℂ B)
    (u : A) (v : B) :
    (∑ p : I×J, (a.equivFun u p.1*b.equivFun v p.2) • C (a p.1) (b p.2))=C u v := by
  classical
  rw [Fintype.sum_prod_type]
  have H : C u v = C (∑ i, a.equivFun u i • a i) (∑ j, b.equivFun v j • b j) := by
    rw [a.sum_equivFun,b.sum_equivFun]
  rw [H]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (a.equivFun u i)]

/-- Exact sharp-stop terminal obstruction: if the retained projected
core on both Gram sides is exactly the old core factored through
the two old coordinate projections, a genuine added first
direction loses a nonzero original column and the full matrix
cannot be extreme. No full second-side split is needed here. -/
theorem original_extreme_excludes_retained_old_core_projection_factorization
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (fullA : ∀ a, (∀ b, C a b=0) → a=0)
    (S : Submodule ℂ E) (Sp : Submodule ℂ E')
    (P : A →ₗ[ℂ] A) (Q : B →ₗ[ℂ] B)
    (proj : ∀ a b, S.orthogonalProjectionFn (C a b)=C (P a) (Q b))
    (projp : ∀ a b, Sp.orthogonalProjectionFn (Cp a b)=Cp (P a) (Q b))
    (someCore : ∃ u v, C (P u) (Q v)≠0)
    (extraFirst : ∃ a, a≠0 ∧ P a=0)
    (a : Basis I ℂ A) (b : Basis J ℂ B) (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0≤r ∧ Y=(r:ℂ) • X) :
    False := by
  classical
  obtain ⟨u,hu,hPu⟩ := extraFirst
  have H : ∃ v, C u v≠0 := by
    by_contra! h
    exact hu (fullA u h)
  obtain ⟨v,hv⟩ := H
  have retained : CrossGram (fun i j => S.orthogonalProjection (C (a i) (b j)))
      (fun i j => Sp.orthogonalProjection (Cp (a i) (b j))) := by
    intro i k j l
    change ⟪Sp.orthogonalProjectionFn (Cp (a i) (b j)),Sp.orthogonalProjectionFn (Cp (a k) (b l))⟫_ℂ =
      ⟪S.orthogonalProjectionFn (C (a k) (b j)),S.orthogonalProjectionFn (C (a i) (b l))⟫_ℂ
    rw [proj,proj,projp,projp]
    exact g _ _ _ _
  have coreCoord : ∃ i j, S.orthogonalProjection (C (a i) (b j))≠0 := by
    by_contra! h
    obtain ⟨u,v,hv⟩ := someCore
    apply hv
    have K : S.orthogonalProjection (C u v)=0 := by
      rw [←gram_columns_linear_product_expansion C a b u v,map_sum]
      simp [map_smul,h]
    have HH := congrArg (fun x : S => x.1) K
    exact (proj u v).symm.trans HH
  let x (p : I×J) := a.equivFun u p.1*b.equivFun v p.2
  have hx : (∑ p, x p • C (a p.1) (b p.2))=C u v :=
    gram_columns_linear_product_expansion C a b u v
  have lost : S.orthogonalProjection (∑ i, x i • C (a i.1) (b i.2))=0 := by
    rw [hx]
    apply Subtype.ext
    change S.orthogonalProjectionFn (C u v)=0
    rw [proj,hPu,map_zero,LinearMap.zero_apply]
  apply nonextreme_of_nonzero_retained_gram_with_lost_column
    (fun i j => C (a i) (b j)) (fun i j => Cp (a i) (b j)) _ S Sp retained coreCoord
    x lost (by rw [hx]; exact hv) X hX extreme
  exact fun i k j l => g (a i) (a k) (b j) (b l)

#print axioms original_extreme_excludes_retained_old_core_projection_factorization

end PPTRank
