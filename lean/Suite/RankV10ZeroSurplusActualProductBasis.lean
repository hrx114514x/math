import Suite.RankV10PrimedAntilinear
import Suite.RankV10CommonImageJointFactorization
import Suite.RankV10ProductFreeStrictLocalRank
import Suite.RankV10RankOneSecondSplitBudget
import Suite.RankMaximalSlice
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace PPTRank
open Module.End
set_option maxHeartbeats 1700000
open scoped InnerProductSpace Matrix BigOperators ComplexOrder

/-- Rank equal to the actual second local dimension guarantees a
literal rank-one second slice. The argument works in the ambient
space of any compression: the injective reference fills precisely
the actual old Gram span, not necessarily all ambient outputs. -/
theorem gram_rank_equal_second_dimension_has_rank_one_second_slice
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C₀ a b) Cp)
    (fullB : ∀ b, (∀ a, C₀ a b=0) → b=0)
    (hRank : Module.finrank ℂ (gramSpan C₀ ⊤ ⊤)=Module.finrank ℂ B) :
    ∃ b : B, b≠0 ∧ Module.finrank ℂ (LinearMap.range (C₀.flip b))=1 := by
  classical
  obtain ⟨a₀,ha₀⟩ := exists_injective_ppt_slice C₀ Cp g fullB
  obtain ⟨Q,gQ⟩ := actual_crossed_gram_swap_inputs (fun a b => C₀ a b) Cp g
  have hIn : LinearMap.range (C₀ a₀) ≤ gramSpan C₀ ⊤ ⊤ := by
    rintro _ ⟨b,rfl⟩
    exact Submodule.subset_span ⟨a₀,Submodule.mem_top,b,Submodule.mem_top,rfl⟩
  have hDim := LinearMap.finrank_range_of_inj ha₀
  have hEq := Submodule.eq_of_le_of_finrank_le hIn (hRank.trans hDim.symm).le
  have hC(a : A) (b : B) : C₀ a b ∈ LinearMap.range (C₀ a₀) :=
    hEq.symm ▸ Submodule.subset_span ⟨a,Submodule.mem_top,b,Submodule.mem_top,rfl⟩
  obtain ⟨T,hT,hspan,_⟩ :=
    crossed_gram_common_image_joint_factorization C₀.flip Q gQ a₀ ha₀ hC
  let J (χ : A → ℂ) := ⨅ a, (T a).eigenspace (χ a)
  have hJ : ∃ χ, J χ ≠ ⊥ := by
    by_contra! H
    exact top_ne_bot (hspan.symm.trans (iSup_eq_bot.mpr H))
  obtain ⟨χ,hχ⟩ := hJ
  obtain ⟨b,hb,hb0⟩ := (Submodule.ne_bot_iff _).mp hχ
  have hTχ (a : A) : T a b = χ a • b := by
    have hx : b ∈ (T a).eigenspace (χ a) := (iInf_le (fun x : A => (T x).eigenspace (χ x)) a) hb
    rw [eigenspace,genEigenspace_one] at hx
    exact sub_eq_zero.mp hx
  have row (a : A) : C₀ a b=χ a • C₀ a₀ b := by
    have h := hT a b
    change C₀ a₀ (T a b)=C₀ a b at h
    rw [hTχ,map_smul] at h
    exact h.symm
  have hv : C₀ a₀ b≠0 := fun h => hb0 (ha₀ (by simpa only [map_zero] using h))
  have hLine : LinearMap.range (C₀.flip b)=Submodule.span ℂ {C₀ a₀ b} := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨χ a,(row a).symm⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨a₀,rfl⟩
  exact ⟨b,hb0,by rw [hLine,finrank_span_singleton hv]⟩

#print axioms gram_rank_equal_second_dimension_has_rank_one_second_slice

/-- Source zero-surplus decomposition with an actual second basis:
each second basis vector is a pure product slice, and the Gram
output lines are genuinely mutually orthogonal. -/
theorem full_second_rank_equality_has_actual_orthonormal_product_basis
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C₀ a b) Cp)
    (fullB : ∀ b, (∀ a, C₀ a b=0) → b=0)
    (hRank : Module.finrank ℂ (gramSpan C₀ ⊤ ⊤)=Module.finrank ℂ B) :
    ∃ (e : Basis (Fin (Module.finrank ℂ B)) ℂ B)
      (u : Fin (Module.finrank ℂ B) → E)
      (l : Fin (Module.finrank ℂ B) → (A →ₗ[ℂ] ℂ)),
      Orthonormal ℂ u ∧
      (∀ i, l i ≠ 0) ∧ ∀ i a, C₀ a (e i) = l i a • u i := by
  classical
  let S := gramSpan C₀ ⊤ ⊤
  obtain ⟨a₀,ha₀⟩ := exists_injective_ppt_slice C₀ Cp g fullB
  obtain ⟨Q,gQ⟩ := actual_crossed_gram_swap_inputs (fun a b => C₀ a b) Cp g
  have hIn : LinearMap.range (C₀ a₀) ≤ S := by
    rintro _ ⟨b,rfl⟩
    exact Submodule.subset_span ⟨a₀,Submodule.mem_top,b,Submodule.mem_top,rfl⟩
  have hDim := LinearMap.finrank_range_of_inj ha₀
  have hEq := Submodule.eq_of_le_of_finrank_le hIn (hRank.trans hDim.symm).le
  have hC (a : A) (b : B) : C₀ a b ∈ LinearMap.range (C₀ a₀) :=
    hEq.symm ▸ Submodule.subset_span ⟨a,Submodule.mem_top,b,Submodule.mem_top,rfl⟩
  obtain ⟨T,hT,hspan,hFact⟩ :=
    crossed_gram_common_image_joint_factorization C₀.flip Q gQ a₀ ha₀ hC
  let Z : B ≃ₗ[ℂ] S := (LinearEquiv.ofInjective (C₀ a₀) ha₀).trans (LinearEquiv.ofEq _ _ hEq)
  have hZ (b : B) : (Z b : E)=C₀ a₀ b := rfl
  let J (χ : A → ℂ) := ⨅ a, (T a).eigenspace (χ a)
  let K (χ : A → ℂ) := (J χ).map Z.toLinearMap
  have hJe (χ : A → ℂ) (b : B) (hb : b ∈ J χ) (a : A) :
      T a b = χ a • b := by
    have hx : b ∈ (T a).eigenspace (χ a) := (iInf_le (fun x : A => (T x).eigenspace (χ x)) a) hb
    rw [eigenspace,genEigenspace_one] at hx
    exact sub_eq_zero.mp hx
  have hOrth : OrthogonalFamily ℂ (fun χ => K χ) (fun χ => (K χ).subtypeₗᵢ) := by
    intro χ ψ hneq v w
    obtain ⟨b,hb,hvb⟩ := v.2
    obtain ⟨c,hc,hwc⟩ := w.2
    have H := (hFact χ ψ b c (hJe χ b hb) (hJe ψ c hc)).2 hneq a₀ a₀
    change inner (𝕜:=ℂ) ((v : S) : E) ((w : S) : E)=0
    rw [←hvb,←hwc]
    change inner (𝕜:=ℂ) (Z b : E) (Z c : E)=0
    rw [hZ,hZ]
    exact H
  have hK : (⨆ χ, K χ)=⊤ := by
    change (⨆ χ, Submodule.map Z.toLinearMap (J χ))=⊤
    rw [←Submodule.map_iSup,show (⨆ χ, J χ)=⊤ from hspan,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (show Function.Surjective Z.toLinearMap from Z.surjective)
  let Active := {χ : A → ℂ // K χ ≠ ⊥}
  let K' (χ : Active) := K χ.1
  have hOrth' : OrthogonalFamily ℂ (fun χ => K' χ) (fun χ => (K' χ).subtypeₗᵢ) :=
    hOrth.comp Subtype.val_injective
  have hAct (χ : Active) : ∃ v : K' χ, ‖v‖=1 := by
    have hp := Nat.pos_of_ne_zero (fun H => χ.2 (Submodule.finrank_eq_zero.mp H))
    let i : Fin (Module.finrank ℂ (K' χ)) := ⟨0,hp⟩
    exact ⟨stdOrthonormalBasis ℂ (K' χ) i,(stdOrthonormalBasis ℂ (K' χ)).orthonormal.norm_eq_one i⟩
  choose v hv using hAct
  have hON : Orthonormal ℂ (fun χ : Active => (v χ : S)) :=
    ⟨hv,fun i j h => hOrth' h (v i) (v j)⟩
  letI : Finite Active := hON.linearIndependent.finite
  letI : Fintype Active := Fintype.ofFinite Active
  have hK' : (⨆ χ, K' χ)=⊤ := by
    apply top_unique
    rw [←hK]
    apply iSup_le
    intro χ
    by_cases h : K χ = ⊥
    · simp [h]
    · exact le_iSup K' ⟨χ,h⟩
  let H := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hOrth'.independent hK'
  let f := H.subordinateOrthonormalBasis (show Module.finrank ℂ S=Module.finrank ℂ B from hRank) hOrth'
  let e := f.toBasis.map Z.symm
  let u (i : Fin (Module.finrank ℂ B)) : E := (f i : S)
  let l (i : Fin (Module.finrank ℂ B)) : A →ₗ[ℂ] ℂ :=
    (innerSL ℂ (u i)).toLinearMap.comp (C₀.flip (e i))
  have hnorm (i : Fin (Module.finrank ℂ B)) : inner (𝕜:=ℂ) (u i) (u i)=1 := by
    change inner (𝕜:=ℂ) (f i) (f i)=1
    rw [inner_self_eq_norm_sq_to_K,f.orthonormal.norm_eq_one]
    norm_num
  have he (i : Fin (Module.finrank ℂ B)) : C₀ a₀ (e i)=u i := by
    rw [←hZ]
    change ((Z (Z.symm (f i)) : S) : E) = (f i : E)
    rw [Z.apply_symm_apply]
  have hrow (i : Fin (Module.finrank ℂ B)) (a : A) : C₀ a (e i)=l i a • u i := by
    let χ := H.subordinateOrthonormalBasisIndex hRank i hOrth'
    have hi : f i ∈ K' χ := H.subordinateOrthonormalBasis_subordinate hRank i hOrth'
    change f i ∈ K χ.1 at hi
    obtain ⟨b,hb,heb⟩ := hi
    have hb' : b=e i := by
      apply Z.injective
      change Z b=Z (Z.symm (f i))
      rwa [Z.apply_symm_apply]
    have h := hT a (e i)
    change C₀ a₀ (T a (e i))=C₀ a (e i) at h
    rw [hJe χ.1 (e i) (hb' ▸ hb),map_smul,he] at h
    have hl : l i a=χ.1 a := by
      change inner (𝕜:=ℂ) (u i) (C₀ a (e i))=χ.1 a
      rw [←h,inner_smul_right,hnorm,mul_one]
    rw [hl,←h]
  refine ⟨e,u,?_⟩
  refine ⟨l,?_⟩
  refine ⟨⟨f.orthonormal.1,f.orthonormal.2⟩,?_,hrow⟩
  intro i h
  have H : l i a₀=1 := by
    change inner (𝕜:=ℂ) (u i) (C₀ a₀ (e i))=1
    rw [he,hnorm]
  rw [h,LinearMap.zero_apply] at H
  exact zero_ne_one H

#print axioms full_second_rank_equality_has_actual_orthonormal_product_basis

/-- The zero-surplus Gram matrix is a literal sum of pure product
projectors in any original first and second bases. -/
theorem actual_zero_surplus_gram_has_literal_product_expansion
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C₀ a b) Cp)
    (fullB : ∀ b, (∀ a, C₀ a b=0) → b=0)
    (hRank : Module.finrank ℂ (gramSpan C₀ ⊤ ⊤)=Module.finrank ℂ B)
    (a : Basis I ℂ A) (b : Basis J ℂ B) :
    ∃ (p : Fin (Module.finrank ℂ B) → I → ℂ) (q : Fin (Module.finrank ℂ B) → J → ℂ),
      (∀ k, ∃ i j, p k i*q k j ≠ 0) ∧
      actualGramMatrix (fun ij : I×J => C₀ (a ij.1) (b ij.2)) =
        ∑ k, productRowGram (p k) (q k) := by
  classical
  obtain ⟨e,u,l,hone,hln,hrow⟩ :=
    full_second_rank_equality_has_actual_orthonormal_product_basis C₀ Cp g fullB hRank
  let r (i : Fin (Module.finrank ℂ B)) : B →ₗ[ℂ] ℂ := e.coord i
  let p (i : Fin (Module.finrank ℂ B)) (j : I) := l i (a j)
  let q (i : Fin (Module.finrank ℂ B)) (j : J) := r i (b j)
  have hExp (x : A) (y : B) : C₀ x y=∑ k, (l k x*r k y) • u k := by
    conv_lhs => rw [← e.sum_repr y]
    simp only [map_sum,map_smul,hrow,r,Basis.coord_apply,smul_smul,mul_comm]
  have hON (i j : Fin (Module.finrank ℂ B)) :
      inner (𝕜:=ℂ) (u i) (u j)= if i=j then 1 else 0 :=
    orthonormal_iff_ite.mp hone i j
  refine ⟨p,q,?_,?_⟩
  · intro k
    have h1 : ∃ i, l k (a i) ≠ 0 := by
      by_contra! h
      exact hln k (a.ext fun i => by simpa only [LinearMap.zero_apply] using h i)
    have h2 : ∃ j, r k (b j) ≠ 0 := by
      by_contra! h
      have h0 : r k=0 := b.ext fun j => by simpa only [LinearMap.zero_apply] using h j
      have hh := DFunLike.congr_fun h0 (e k)
      simp [r,Basis.coord_apply] at hh
    obtain ⟨i,hi⟩ := h1
    obtain ⟨j,hj⟩ := h2
    exact ⟨i,j,mul_ne_zero hi hj⟩
  · apply Matrix.ext
    intro i j
    simp only [actualGramMatrix,Matrix.of_apply,Matrix.sum_apply,productRowGram]
    rw [hExp,hExp,sum_inner]
    apply Finset.sum_congr rfl
    intro k _
    rw [inner_sum]
    simp_rw [inner_smul_left,inner_smul_right,starRingEnd_apply,hON]
    rw [Finset.sum_eq_single k]
    · simp [p,q]
    · intro s _ hs
      simp [hs,Ne.symm hs]
    · simp

#print axioms actual_zero_surplus_gram_has_literal_product_expansion


/-- Literal extreme PPT cannot have rank equal to its positive full
second local rank unless it is a scalar product projector. This uses a
matched actual rank-one slice, not a low-rank classification. -/
theorem actual_extreme_nonproduct_excludes_zero_second_surplus
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C₀ a b) Cp)
    (fullB : ∀ b, (∀ a, C₀ a b=0) → b=0)
    (hRank : Module.finrank ℂ (gramSpan C₀ ⊤ ⊤)=Module.finrank ℂ B)
    (e : Basis I ℂ A) (f : Basis J ℂ B)
    (M : Matrix (I×J) (I×J) ℂ)
    (hM : M=actualGramMatrix (fun p : I×J => C₀ (e p.1) (f p.2)))
    (extreme : ∀ Y Z, Y+Z=M → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • M)
    (nonproduct : ∀ (a : I → ℂ) (b : J → ℂ) (c : ℂ), M ≠ c • productRowGram a b) :
    False := by
  classical
  obtain ⟨b₀,hb₀,hrank⟩ := gram_rank_equal_second_dimension_has_rank_one_second_slice C₀ Cp g fullB hRank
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
  have hI : ∃ i, l (e i) ≠ 0 := by
    by_contra! h
    have h0 : l=0 := e.ext fun i => by simpa only [LinearMap.zero_apply] using h i
    exact zero_ne_one (by simpa only [h0,LinearMap.zero_apply] using hl₀)
  have hJ : ∃ j, r (f j) ≠ 0 := by
    by_contra! h
    have h0 : rr=0 := f.ext fun j => by simpa only [hrr,LinearMap.zero_apply] using h j
    exact hr (by simpa only [hrr,LinearMap.zero_apply] using DFunLike.congr_fun h0 b₀)
  obtain ⟨i,hi⟩ := hI
  obtain ⟨j,hj⟩ := hJ
  exact extreme_nonproduct_excludes_abstract_matched_rows
    (fun i j => C₀ (e i) (f j)) (fun i j => Cp (e i) (f j))
    (fun i z j w => g (e i) (e z) (f j) (f w)) M hM extreme nonproduct
    u up (fun i => l (e i)) (fun j => r (f j)) (fun i j => ro (e i) (f j)) (fun i j => rp (e i) (f j))
    ⟨i,j,mul_ne_zero hi hj⟩ (fun i z j w => res (e i) (e z) (f j) (f w))

#print axioms actual_extreme_nonproduct_excludes_zero_second_surplus


/-- Any scalar product projector has rank at most one in the literal
matrix range, without assumptions of positivity or nonzero scalar. -/
theorem scalar_productRowGram_rank_le_one
    {I J : Type} [Fintype I] [Fintype J]
    (q : I → ℂ) (r : J → ℂ) (c : ℂ) :
    Module.finrank ℂ (LinearMap.range (c • productRowGram q r).mulVecLin) ≤ 1 := by
  classical
  let v (p : I×J) := star (q p.1*r p.2)
  have h : LinearMap.range (c • productRowGram q r).mulVecLin ≤ Submodule.span ℂ {v} := by
    rintro _ ⟨x,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c * ∑ p : I×J, (q p.1*r p.2)*x p,?_⟩
    ext p
    simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
      Matrix.smul_apply,productRowGram,Matrix.of_apply, v]
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h' := Submodule.finrank_mono h
  by_cases hv : v=0
  · have h0 : Module.finrank ℂ (Submodule.span ℂ {v})=0 := by
      rw [hv,Submodule.span_zero_singleton,finrank_bot]
    omega
  · exact h'.trans (finrank_span_singleton hv).le

/-- A literal extreme PPT matrix with rank at least two cannot have
Gram rank equal to its full second support dimension. -/
theorem actual_extreme_rank_at_least_two_excludes_zero_second_surplus
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C₀ a b) Cp)
    (fullB : ∀ b, (∀ a, C₀ a b=0) → b=0)
    (e : Basis I ℂ A) (f : Basis J ℂ B) (M : Matrix (I×J) (I×J) ℂ)
    (hM : M=actualGramMatrix (fun p : I×J => C₀ (e p.1) (f p.2)))
    (extreme : ∀ Y Z, Y+Z=M → Y.PosSemidef → (partialFirst Y).PosSemidef →
      Z.PosSemidef → (partialFirst Z).PosSemidef → ∃ r : ℝ, 0 ≤ r ∧ Y=(r:ℂ) • M)
    (hrank : 2 ≤ Module.finrank ℂ (LinearMap.range M.mulVecLin)) :
    Module.finrank ℂ (gramSpan C₀ ⊤ ⊤) ≠ Module.finrank ℂ B := by
  intro hRank
  apply actual_extreme_nonproduct_excludes_zero_second_surplus C₀ Cp g fullB hRank e f M hM extreme
  intro a b c h
  rw [h] at hrank
  have hi := scalar_productRowGram_rank_le_one a b c
  omega

#print axioms scalar_productRowGram_rank_le_one
#print axioms actual_extreme_rank_at_least_two_excludes_zero_second_surplus

end PPTRank
