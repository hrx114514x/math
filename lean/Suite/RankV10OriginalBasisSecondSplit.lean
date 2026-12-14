import Suite.RankV10InnerRankComparisonProductFree
import Suite.RankV10ArbitraryActualDescent
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 4000000

private theorem complex_matrix_smul_range_eq_of_nonzero
    {I : Type*} [Fintype I] (X : Matrix I I ℂ) (c : ℂ) (hc : c≠0) :
    LinearMap.range (c • X).mulVecLin=LinearMap.range X.mulVecLin := by
  classical
  have H : (c • X).mulVecLin=c • X.mulVecLin := by
    apply LinearMap.ext
    intro u
    funext i
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.smul_apply,
      LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [H]
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨c • u,by rw [map_smul]; rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨c⁻¹ • u,by rw [LinearMap.smul_apply,map_smul,smul_smul,mul_inv_cancel₀ hc,one_smul]⟩

/-- A genuine second-side orthogonal block split contradicts extremality
in the caller's arbitrary original bases, with no basis-change invariance
hypothesis. Each summand is built by the actual complementary projection. -/
theorem original_basis_ppt_extreme_excludes_actual_orthogonal_second_split
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (Q R : Submodule ℂ B) (hQR : IsCompl Q R)
    (orth : ∀ a c (b : Q) (d : R), ⟪C a b,C c d⟫_ℂ=0)
    (nQ : ∃ (a : A) (b : Q), C a b≠0) (nR : ∃ (a : A) (b : R), C a b≠0)
    (a : Basis I ℂ A) (b : Basis J ℂ B) (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (extreme : ∀ Y Z, Y+Z=X → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0≤r ∧ Y=(r:ℂ) • X) :
    False := by
  classical
  let q := Q.linearProjOfIsCompl R hQR
  let r := R.linearProjOfIsCompl Q hQR.symm
  let D (a : A) (b : B) := C a (q b)
  let F (a : A) (b : B) := C a (r b)
  let Dp (a : A) (b : B) := Cp a (q b)
  let Fp (a : A) (b : B) := Cp a (r b)
  let Dlin : A →ₗ[ℂ] B →ₗ[ℂ] E :=
    (LinearMap.llcomp ℂ B B E).flip (Q.subtype.comp q) |>.comp C
  let Y := actualGramMatrix (fun p : I×J => D (a p.1) (b p.2))
  let Z := actualGramMatrix (fun p : I×J => F (a p.1) (b p.2))
  let Yp := actualGramMatrix (fun p : I×J => Dp (a p.1) (b p.2))
  let Zp := actualGramMatrix (fun p : I×J => Fp (a p.1) (b p.2))
  have hYp : partialFirst Y=Yp := by
    ext i j
    exact (g (a i.1) (a j.1) (q (b i.2)) (q (b j.2))).symm
  have hZp : partialFirst Z=Zp := by
    ext i j
    exact (g (a i.1) (a j.1) (r (b i.2)) (r (b j.2))).symm
  have sum (a : A) (b : B) : C a b=D a b+F a b := by
    rw [←map_add]
    exact congrArg (C a) (Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hQR b).symm
  have hsum : Y+Z=X := by
    rw [hX]
    ext i j
    change ⟪D (a i.1) (b i.2),D (a j.1) (b j.2)⟫_ℂ+
      ⟪F (a i.1) (b i.2),F (a j.1) (b j.2)⟫_ℂ=⟪C (a i.1) (b i.2),C (a j.1) (b j.2)⟫_ℂ
    rw [sum (a i.1) (b i.2),sum (a j.1) (b j.2),inner_add_left,inner_add_right,inner_add_right]
    have h1 : ⟪D (a i.1) (b i.2),F (a j.1) (b j.2)⟫_ℂ=0 := orth _ _ _ _
    have h2 : ⟪F (a i.1) (b i.2),D (a j.1) (b j.2)⟫_ℂ=0 := by
      rw [←inner_conj_symm]
      change (starRingEnd ℂ) ⟪D (a j.1) (b j.2),F (a i.1) (b i.2)⟫_ℂ=0
      rw [show ⟪D (a j.1) (b j.2),F (a i.1) (b i.2)⟫_ℂ=0 from orth _ _ _ _,map_zero]
    rw [h1,h2,zero_add,add_zero]
  have hSpan : gramSpan Dlin ⊤ ⊤=gramSpan C ⊤ Q := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a,ha,b,_,rfl⟩
      exact Submodule.subset_span ⟨a,ha,q b,(q b).2,rfl⟩
    · rintro _ ⟨a,ha,b,hb,rfl⟩
      refine Submodule.subset_span ⟨a,ha,b,Submodule.mem_top,?_⟩
      change C a (q b)=C a b
      rw [show q b=⟨b,hb⟩ from Submodule.linearProjOfIsCompl_apply_left hQR ⟨b,hb⟩]
  have hRankY : Module.finrank ℂ (LinearMap.range Y.mulVecLin)=Module.finrank ℂ (gramSpan C ⊤ Q) := by
    change Module.finrank ℂ (LinearMap.range
      (actualGramMatrix (fun p : I×J => Dlin (a p.1) (b p.2))).mulVecLin)=_
    rw [matrix_gram_range_finrank_eq_column_span,←gramSpan_top_eq_basis_rectangle_span Dlin a b,hSpan]
  have hRankX : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Module.finrank ℂ (gramSpan C ⊤ ⊤) := by
    rw [hX,matrix_gram_range_finrank_eq_column_span,←gramSpan_top_eq_basis_rectangle_span C a b]
  have hOrth : Disjoint (gramSpan C ⊤ Q) (gramSpan C ⊤ R) := by
    apply Submodule.disjoint_def.mpr
    intro z hz hz'
    have oth : ∀ x ∈ gramSpan C ⊤ Q, ∀ y ∈ gramSpan C ⊤ R, ⟪x,y⟫_ℂ=0 := by
      intro x hx y hy
      induction hx, hy using Submodule.span_induction₂ with
      | mem_mem x y hx hy =>
        obtain ⟨a,_,q,hq,rfl⟩ := hx
        obtain ⟨b,_,r,hr,rfl⟩ := hy
        exact orth a b ⟨q,hq⟩ ⟨r,hr⟩
      | zero_left => simp
      | zero_right => simp
      | add_left _ _ _ _ _ _ h₁ h₂ => simp [inner_add_left,h₁,h₂]
      | add_right _ _ _ _ _ _ h₁ h₂ => simp [inner_add_right,h₁,h₂]
      | smul_left _ _ _ _ _ h => simp [inner_smul_left,h]
      | smul_right _ _ _ _ _ h => simp [inner_smul_right,h]
    exact (@inner_self_eq_zero ℂ _ _ _ _).mp (oth z hz z hz')
  have hpos (T : Submodule ℂ B) (hn : ∃ (a : A) (b : T), C a b≠0) :
      0<Module.finrank ℂ (gramSpan C ⊤ T) := by
    obtain ⟨a,b,hb⟩ := hn
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨C a b,Submodule.subset_span ⟨a,Submodule.mem_top,b,b.2,rfl⟩⟩,?_⟩
    exact fun h => hb (congrArg Subtype.val h)
  have main := disjoint_second_split_actual_compressed_ranks_add C Q R hQR hOrth ⊤
  have hEqQ : gramSpan ((LinearMap.domRestrict' Q).comp C) ⊤ ⊤=gramSpan C ⊤ Q := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a,ha,b,_,rfl⟩; exact Submodule.subset_span ⟨a,ha,b,b.2,rfl⟩
    · rintro _ ⟨a,ha,b,hb,rfl⟩; exact Submodule.subset_span ⟨a,ha,⟨b,hb⟩,Submodule.mem_top,rfl⟩
  have hEqR : gramSpan ((LinearMap.domRestrict' R).comp C) ⊤ ⊤=gramSpan C ⊤ R := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a,ha,b,_,rfl⟩; exact Submodule.subset_span ⟨a,ha,b,b.2,rfl⟩
    · rintro _ ⟨a,ha,b,hb,rfl⟩; exact Submodule.subset_span ⟨a,ha,⟨b,hb⟩,Submodule.mem_top,rfl⟩
  have hRank := main.1
  rw [hEqQ,hEqR,←hRankY,←hRankX] at hRank
  obtain ⟨z,_,hz⟩ := extreme Y Z hsum (actualGramMatrix_psd _) (hYp.symm ▸ actualGramMatrix_psd _)
    (actualGramMatrix_psd _) (hZp.symm ▸ actualGramMatrix_psd _)
  by_cases h0 : (z:ℂ)=0
  · have Hz : Y=0 := hz.trans (by rw [h0,zero_smul])
    have Z0 : (0 : Matrix (I×J) (I×J) ℂ).mulVecLin=0 := by
      apply LinearMap.ext
      intro x
      change (0 : Matrix (I×J) (I×J) ℂ) *ᵥ x=0
      simp
    rw [Hz,Z0,LinearMap.range_zero,finrank_bot] at hRankY
    exact (Nat.ne_of_gt (hpos Q nQ)) hRankY.symm
  · have He := complex_matrix_smul_range_eq_of_nonzero X z h0
    rw [←hz] at He
    rw [He] at hRank
    have H := hpos R nR
    omega

#print axioms original_basis_ppt_extreme_excludes_actual_orthogonal_second_split

end PPTRank
