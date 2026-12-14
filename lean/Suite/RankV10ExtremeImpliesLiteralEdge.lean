import Suite.RankV10LiteralEdgeBoundBase
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 2500000

private theorem equal_norm_padded_gram_row
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : E) (R : ℝ) (hR : 0<R) (hu : ‖u‖^2≤R) :
    ∃ w : WithLp 2 (E × ℂ), ⟪w,w⟫_ℂ=1 ∧
      ∀ z : E, ⟪w,(WithLp.equiv 2 (E × ℂ)).symm (z,0)⟫_ℂ =
        ((Real.sqrt R)⁻¹ : ℝ) • ⟪u,z⟫_ℂ := by
  let p : WithLp 2 (E × ℂ) := (WithLp.equiv 2 (E × ℂ)).symm
    (u,((Real.sqrt (R-‖u‖^2)):ℂ))
  let s : ℝ := (Real.sqrt R)⁻¹
  let w : WithLp 2 (E × ℂ) := s • p
  have hp : ‖p‖=Real.sqrt R := by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖u‖^2+‖((Real.sqrt (R-‖u‖^2)):ℂ)‖^2)=Real.sqrt R
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (sub_nonneg.mpr hu)]
    congr 1
    ring
  have hw : ‖w‖=1 := by
    rw [show w=s • p from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),hp]
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 hR).ne'
  refine ⟨w,by rw [inner_self_eq_norm_sq_to_K,hw]; norm_num,?_⟩
  intro z
  change ⟪(s:ℂ) • p,(WithLp.equiv 2 (E × ℂ)).symm (z,0)⟫_ℂ=(s:ℂ)*⟪u,z⟫_ℂ
  rw [inner_smul_left,Complex.conj_ofReal,WithLp.prod_inner_apply]
  change (s:ℂ)*(⟪u,z⟫_ℂ+⟪((Real.sqrt (R-‖u‖^2)):ℂ),0⟫_ℂ)=(s:ℂ)*⟪u,z⟫_ℂ
  rw [inner_zero_right,add_zero]

private theorem row_from_literal_gram_range
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : I → E) (z : I → ℂ) (hz : z ∈ LinearMap.range (actualGramMatrix F).mulVecLin) :
    ∃ u : E, ∀ i, ⟪u,F i⟫_ℂ=star (z i) := by
  obtain ⟨x,hx⟩ := hz
  refine ⟨∑ i, x i • F i,fun i => ?_⟩
  have h := congrFun hx i
  change ((actualGramMatrix F).mulVec x) i=z i at h
  rw [←inner_conj_symm,←h]
  rw [starRingEnd_apply]
  apply congrArg (star : ℂ → ℂ)
  simp only [inner_sum,inner_smul_right,actualGramMatrix,Matrix.mulVec,dotProduct,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- Non-rank-one extremality excludes a matched product in the two
literal ranges. The two recovering Gram rows need not originally have
equal norm: genuine orthogonal padding equalizes them before splitting. -/
theorem literal_extreme_crossed_gram_is_edge_of_rank_ge_two
    {I J E E' : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : I → J → E) (Cp : I → J → E')
    (g : CrossGram C Cp)
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C p.1 p.2))
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • X)
    (hRank : 2≤Module.finrank ℂ (LinearMap.range X.mulVecLin)) :
    LiteralPPTEdge (I:=I) (J:=J) X := by
  classical
  intro x y hxy hx hxp
  have hXp : partialFirst X=actualGramMatrix (fun p : I×J => Cp p.1 p.2) := by
    rw [hX]
    ext i j
    exact (g i.1 j.1 i.2 j.2).symm
  rw [hX] at hx
  rw [hXp] at hxp
  obtain ⟨u,hu⟩ := row_from_literal_gram_range (fun p : I×J => C p.1 p.2) _ hx
  obtain ⟨up,hup⟩ := row_from_literal_gram_range (fun p : I×J => Cp p.1 p.2) _ hxp
  let R := 1+‖u‖^2+‖up‖^2
  have hR : 0<R := by positivity
  obtain ⟨w,hw,hr⟩ := equal_norm_padded_gram_row u R hR (by dsimp [R]; linarith [sq_nonneg ‖up‖])
  obtain ⟨wp,hwp,hrp⟩ := equal_norm_padded_gram_row up R hR (by dsimp [R]; linarith [sq_nonneg ‖u‖])
  let F (i : I) (j : J) : WithLp 2 (E × ℂ) := (WithLp.equiv 2 _).symm (C i j,0)
  let Fp (i : I) (j : J) : WithLp 2 (E' × ℂ) := (WithLp.equiv 2 _).symm (Cp i j,0)
  let s : ℝ := (Real.sqrt R)⁻¹
  let l (i : I) := (s:ℂ)*star (x i)
  let r (j : J) := star (y j)
  have normF (i k : I) (j m : J) : ⟪F i j,F k m⟫_ℂ=⟪C i j,C k m⟫_ℂ := by
    rw [WithLp.prod_inner_apply]
    change ⟪C i j,C k m⟫_ℂ+⟪(0:ℂ),0⟫_ℂ=_
    simp
  have normFp (i k : I) (j m : J) : ⟪Fp i j,Fp k m⟫_ℂ=⟪Cp i j,Cp k m⟫_ℂ := by
    rw [WithLp.prod_inner_apply]
    change ⟪Cp i j,Cp k m⟫_ℂ+⟪(0:ℂ),0⟫_ℂ=_
    simp
  have gF : CrossGram F Fp := fun x z y w => (normFp _ _ _ _).trans ((g x z y w).trans (normF _ _ _ _).symm)
  have hF : X=actualGramMatrix (fun p : I×J => F p.1 p.2) := by
    rw [hX]
    ext p q
    exact (normF _ _ _ _).symm
  have ro (i : I) (j : J) : ⟪w,F i j⟫_ℂ=l i*r j := by
    rw [show F i j=(WithLp.equiv 2 _).symm (C i j,0) by rfl,hr,hu (i,j)]
    change (s:ℂ)*star (x i*y j)=(s:ℂ)*star (x i)*star (y j)
    rw [star_mul,mul_assoc,mul_comm (star (y j))]
  have rp (i : I) (j : J) : ⟪wp,Fp i j⟫_ℂ=star (l i)*r j := by
    rw [show Fp i j=(WithLp.equiv 2 _).symm (Cp i j,0) by rfl,hrp,hup (i,j)]
    change (s:ℂ)*star (star (x i)*y j)=star ((s:ℂ)*star (x i))*star (y j)
    have hh : star (s:ℂ)=(s:ℂ) := by simp [Complex.star_def]
    rw [star_mul,star_mul,star_star,hh]
    ring
  have hNZ : ∃ i j, l i*r j≠0 := by
    obtain ⟨⟨i,j⟩,h⟩ := Function.ne_iff.mp hxy
    have hs : (s:ℂ)≠0 := by exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr hR).ne'
    refine ⟨i,j,?_⟩
    change (s:ℂ)*star (x i)*star (y j)≠0
    rw [mul_assoc,←star_mul]
    exact mul_ne_zero hs (by simpa only [star_ne_zero,mul_comm] using h)
  have nr (q : I→ℂ) (r : J→ℂ) (c : ℂ) : X≠c • productRowGram q r := by
    intro H
    rw [H] at hRank
    exact (not_lt_of_ge hRank) ((scalar_productRowGram_rank_le_one q r c).trans_lt (by decide))
  exact extreme_nonproduct_excludes_abstract_matched_rows F Fp gF X hF extreme nr
    w wp l r ro rp hNZ (matched_product_row_split gF _ _ hw hwp l r ro rp)

#print axioms literal_extreme_crossed_gram_is_edge_of_rank_ge_two

/-- First partial transpose preserves the literal two-range edge
condition, without any extra relation between the two matrix ranks. -/
theorem literal_ppt_edge_partial_first
    {I J : Type} [Fintype I] [Fintype J] (X : Matrix (I×J) (I×J) ℂ)
    (edge : LiteralPPTEdge X) : LiteralPPTEdge (partialFirst X) := by
  intro x y hn h1 h2
  have hinv : partialFirst (partialFirst X)=X := by ext i j; rfl
  rw [hinv] at h2
  have hstar : (fun p : I×J => star (x p.1)*y p.2)≠0 := by
    obtain ⟨⟨i,j⟩,h⟩ := Function.ne_iff.mp hn
    apply Function.ne_iff.mpr
    refine ⟨(i,j),?_⟩
    change star (x i)*y j≠0
    exact mul_ne_zero (by simpa only [star_ne_zero] using (mul_ne_zero_iff.mp h).1)
      (mul_ne_zero_iff.mp h).2
  apply edge (fun i => star (x i)) y hstar h2
  simpa only [star_star] using h1

#print axioms literal_ppt_edge_partial_first

end PPTRank
