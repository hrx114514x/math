import Suite.RankV10CriticalTwoColumnSpanning
import Suite.RankGram
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

namespace PPTRank
open Module.End
open scoped InnerProductSpace

/-- Distinct eigenvalue components give orthogonal Gram rows in the original
output metric, even when the regularizing linear map is not unitary. -/
theorem clean_two_column_weighted_components_orthogonal
    {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : Module.End ℂ V) (Z : V →ₗ[ℂ] E)
    (horth : ∀ (μ : ℂ) (x z : V), T x=μ • x →
      inner (𝕜:=ℂ) (Z x) (Z ((T-μ • 1) z))=0)
    (μ ν : ℂ) (hne : μ ≠ ν)
    (x y : V) (hx : T x=μ • x) (hy : T y=ν • y) :
    inner (𝕜:=ℂ) (Z x) (Z y)=0 := by
  have h := horth μ x y hx
  have hval : (T-μ • 1) y=(ν-μ) • y := by
    simp [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,hy,sub_smul]
  rw [hval,map_smul,inner_smul_right] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

/-- Exact block factorization of the regular two-column Gram family:
cross blocks vanish, and each retained block carries one second factor. -/
theorem clean_two_column_gram_component_factorization
    {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : Module.End ℂ V) (Z : V →ₗ[ℂ] E)
    (horth : ∀ (μ : ℂ) (x z : V), T x=μ • x →
      inner (𝕜:=ℂ) (Z x) (Z ((T-μ • 1) z))=0)
    (μ ν a b c d : ℂ)
    (x y : V) (hx : T x=μ • x) (hy : T y=ν • y) :
    inner (𝕜:=ℂ) (Z (a • x+b • T x)) (Z (c • y+d • T y)) =
      if μ=ν then star (a+b*μ)*(c+d*ν)*inner (𝕜:=ℂ) (Z x) (Z y) else 0 := by
  have hx' : a • x+b • T x=(a+b*μ) • x := by rw [hx,smul_smul,add_smul]
  have hy' : c • y+d • T y=(c+d*ν) • y := by rw [hy,smul_smul,add_smul]
  rw [hx',hy',map_smul,map_smul,inner_smul_left,inner_smul_right]
  by_cases h : μ=ν
  · rw [if_pos h]
    simp only [starRingEnd_apply]
    ring
  · rw [if_neg h,clean_two_column_weighted_components_orthogonal T Z horth μ ν h x y hx hy,
      mul_zero,mul_zero]

#print axioms clean_two_column_weighted_components_orthogonal
#print axioms clean_two_column_gram_component_factorization

/-- A square regularized crossed Gram family preserves all eigenspaces:
this is the algebraic step that promotes clean pencil factorization to
simultaneous factorization across a full family when an invertible slice exists. -/
theorem clean_regular_gram_maps_preserve_eigenspace
    {V E : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T S : Module.End ℂ V) (Z : V →ₗ[ℂ] E) (hZ : Function.Injective Z)
    (hT : ∀ μ : ℂ, ∀ x z : V, (T-μ • 1) x=0 →
      inner (𝕜:=ℂ) (Z x) (Z ((T-μ • 1) z))=0)
    (hS : ∀ μ : ℂ, ∀ x z : V, (T-μ • 1) x=0 →
      inner (𝕜:=ℂ) (Z (S x)) (Z ((T-μ • 1) z))=0)
    (μ : ℂ) (x : V) (hx : (T-μ • 1) x=0) : (T-μ • 1) (S x)=0 := by
  let D := T-μ • 1
  let K := LinearMap.ker D
  let R := LinearMap.range D
  have hd : Disjoint K R := by
    rw [Submodule.disjoint_def]
    rintro y hy ⟨z,rfl⟩
    exact hZ (by simpa only [map_zero] using inner_self_eq_zero.mp (hT μ _ z hy))
  have hsup : K ⊔ R = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hDimensions := Submodule.finrank_sup_add_finrank_inf_eq K R
    rw [hd.eq_bot,finrank_bot,add_zero] at hDimensions
    exact hDimensions.trans ((add_comm _ _).trans D.finrank_range_add_finrank_ker)
  obtain ⟨u,hu,v,hv,H⟩ := Submodule.mem_sup.mp (hsup.symm ▸ (Submodule.mem_top : S x ∈ (⊤ : Submodule ℂ V)))
  obtain ⟨z,hz⟩ := hv
  have hSZ := hS μ x z hx
  have hTZ := hT μ u z hu
  have hD : D z=v := hz
  change inner (𝕜:=ℂ) (Z (S x)) (Z (D z))=0 at hSZ
  change inner (𝕜:=ℂ) (Z u) (Z (D z))=0 at hTZ
  rw [hD] at hTZ
  rw [hD,←H,map_add,inner_add_left,hTZ,zero_add] at hSZ
  have hv0 : v=0 := hZ (by simpa only [map_zero] using inner_self_eq_zero.mp hSZ)
  rw [hv0,add_zero] at H
  exact H ▸ hu

#print axioms clean_regular_gram_maps_preserve_eigenspace

/-- Multi-input clean Gram families with a common square invertible
reference slice are pairwise commuting after regularization. -/
theorem clean_regular_gram_maps_commute
    {V E : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T S : Module.End ℂ V) (Z : V →ₗ[ℂ] E) (hZ : Function.Injective Z)
    (hT : ∀ μ : ℂ, ∀ x z : V, (T-μ • 1) x=0 →
      inner (𝕜:=ℂ) (Z x) (Z ((T-μ • 1) z))=0)
    (hS : ∀ μ : ℂ, ∀ x z : V, (T-μ • 1) x=0 →
      inner (𝕜:=ℂ) (Z (S x)) (Z ((T-μ • 1) z))=0) :
    Commute T S := by
  have hclean (μ : ℂ) : Disjoint (LinearMap.ker (T-μ • 1)) (LinearMap.range (T-μ • 1)) := by
    rw [Submodule.disjoint_def]
    rintro y hy ⟨z,rfl⟩
    exact hZ (by simpa only [map_zero] using inner_self_eq_zero.mp (hT μ _ z hy))
  have hsp := clean_regular_two_column_pencil_spanning T hclean
  have hk : (⊤ : Submodule ℂ V) ≤ LinearMap.ker (T*S-S*T) := by
    rw [←hsp]
    apply iSup_le
    intro μ x hx
    rw [eigenspace,genEigenspace_one] at hx
    have hx' : (T-μ • 1) x=0 := hx
    have hSx := clean_regular_gram_maps_preserve_eigenspace T S Z hZ hT hS μ x hx'
    have h₁ : T x=μ • x := sub_eq_zero.mp hx'
    have h₂ : T (S x)=μ • S x := sub_eq_zero.mp hSx
    change T (S x)-S (T x)=0
    rw [h₁,h₂,map_smul,sub_self]
  change T*S=S*T
  ext x
  exact sub_eq_zero.mp (show (T*S-S*T) x=0 from hk (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ V)))

#print axioms clean_regular_gram_maps_commute

/-- Original crossed Gram equations induce commuting regularized
slices whenever these slices really land in one injective reference image.
The range containment is explicit, not inferred from injectivity. -/
theorem crossed_gram_regularized_slices_commute
    {V B E E' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : V →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : V → B → E')
    (g : CrossGram (fun x y => C x y) Cp)
    (b₀ b c : B) (T S : Module.End ℂ V)
    (hZ : Function.Injective (C.flip b₀))
    (ht : ∀ x, C (T x) b₀=C x b)
    (hs : ∀ x, C (S x) b₀=C x c) :
    Commute T S := by
  let Z := C.flip b₀
  have h (μ : ℂ) (x : V) : Z ((T-μ • 1) x)=C x (b-μ • b₀) := by
    change C ((T-μ • 1) x) b₀=C x (b-μ • b₀)
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub C,map_smul C,
      ht,map_sub,map_smul]
  apply clean_regular_gram_maps_commute T S Z hZ
  · intro μ x z hx
    have he : C x (b-μ • b₀)=0 := by rw [←h,hx,map_zero]
    rw [h]
    exact (orthog_of_product_zero g he z b₀).1
  · intro μ x z hx
    have he : C x (b-μ • b₀)=0 := by rw [←h,hx,map_zero]
    rw [h]
    change inner (𝕜:=ℂ) (C (S x) b₀) (C z (b-μ • b₀))=0
    rw [hs]
    exact (orthog_of_product_zero g he z c).1

#print axioms crossed_gram_regularized_slices_commute

/-- The singular directions are clean precisely enough to remove the
generalized parts in the simultaneous eigen-decomposition. -/
theorem clean_regular_gram_maxGenEigenspace_eq
    {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : Module.End ℂ V) (Z : V →ₗ[ℂ] E) (hZ : Function.Injective Z)
    (hT : ∀ μ : ℂ, ∀ x z : V, (T-μ • 1) x=0 →
      inner (𝕜:=ℂ) (Z x) (Z ((T-μ • 1) z))=0)
    (μ : ℂ) : T.maxGenEigenspace μ = T.eigenspace μ := by
  have hd : Disjoint (LinearMap.ker (T-μ • 1)) (LinearMap.range (T-μ • 1)) := by
    rw [Submodule.disjoint_def]
    rintro y hy ⟨z,rfl⟩
    exact hZ (by simpa only [map_zero] using inner_self_eq_zero.mp (hT μ _ z hy))
  have hn (k : ℕ) : LinearMap.ker ((T-μ • 1)^k) ≤ LinearMap.ker (T-μ • 1) := by
    induction k with
    | zero =>
      intro v h
      rw [pow_zero] at h
      have hv : v=0 := h
      simp [hv]
    | succ k ih =>
      intro v hv
      change ((T-μ • 1)^k.succ) v = 0 at hv
      rw [pow_succ] at hv
      have h₁ : (T-μ • 1) v ∈ LinearMap.ker ((T-μ • 1)^k) := hv
      exact Submodule.disjoint_def.mp hd _ (ih h₁) ⟨v,rfl⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨k,hk⟩ := mem_genEigenspace_top.mp hx
    rw [eigenspace,genEigenspace_one]
    exact hn _ hk
  · exact (T.genEigenspace μ).monotone le_top

/-- Simultaneous actual eigenspaces span after genuine common-range
crossed Gram regularization, with no cyclicity assumption. -/
theorem crossed_gram_regularized_joint_eigenspaces_span
    {V B E E' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : V →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : V → B → E')
    (g : CrossGram (fun x y => C x y) Cp)
    (b₀ : B) (T : B → Module.End ℂ V)
    (hZ : Function.Injective (C.flip b₀))
    (ht : ∀ b x, C (T b x) b₀=C x b) :
    (⨆ χ : B → ℂ, ⨅ b, (T b).eigenspace (χ b)) = ⊤ := by
  have hPair : Pairwise (fun b c => Commute (T b) (T c)) := fun b c _ =>
    crossed_gram_regularized_slices_commute C Cp g b₀ b c (T b) (T c) hZ (ht b) (ht c)
  have hb (b : B) (μ : ℂ) : (T b).maxGenEigenspace μ=(T b).eigenspace μ := by
    let Z := C.flip b₀
    apply clean_regular_gram_maxGenEigenspace_eq (T b) Z hZ _ μ
    intro ν x z hx
    have hh (v : V) : Z ((T b-ν • 1) v)=C v (b-ν • b₀) := by
      change C ((T b-ν • 1) v) b₀=C v (b-ν • b₀)
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub C,map_smul C,
        ht,map_sub,map_smul]
    have he : C x (b-ν • b₀)=0 := by rw [←hh,hx,map_zero]
    rw [hh]
    exact (orthog_of_product_zero g he z b₀).1
  have H := iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    T hPair (fun b => (T b).iSup_maxGenEigenspace_eq_top)
  simpa only [hb] using H

#print axioms clean_regular_gram_maxGenEigenspace_eq
#print axioms crossed_gram_regularized_joint_eigenspaces_span

/-- Actual Gram factors on simultaneous eigenspaces. They have one
scalar second input character each, and distinct characters are orthogonal. -/
theorem crossed_gram_joint_eigenspace_factorization
    {V B E E' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : V →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : V → B → E')
    (g : CrossGram (fun x y => C x y) Cp)
    (b₀ : B) (T : B → Module.End ℂ V)
    (ht : ∀ b x, C (T b x) b₀=C x b)
    (χ ψ : B → ℂ) (x z : V)
    (hx : ∀ b, T b x=χ b • x) (hz : ∀ b, T b z=ψ b • z) :
    (∀ b c, inner (𝕜:=ℂ) (C x b) (C z c) =
      star (χ b) * ψ c * inner (𝕜:=ℂ) (C x b₀) (C z b₀)) ∧
    (χ ≠ ψ → ∀ b c, inner (𝕜:=ℂ) (C x b) (C z c)=0) := by
  have hx' (b : B) : C x b=χ b • C x b₀ := by
    rw [←ht b x,hx b,map_smul,LinearMap.smul_apply]
  have hz' (b : B) : C z b=ψ b • C z b₀ := by
    rw [←ht b z,hz b,map_smul,LinearMap.smul_apply]
  have hf (b c : B) : inner (𝕜:=ℂ) (C x b) (C z c) =
      star (χ b) * ψ c * inner (𝕜:=ℂ) (C x b₀) (C z b₀) := by
    rw [hx' b,hz' c,inner_smul_left,inner_smul_right,starRingEnd_apply]
    ring
  refine ⟨hf,?_⟩
  intro h b c
  have hdiff : ∃ u, χ u ≠ ψ u := by
    contrapose! h
    exact funext h
  obtain ⟨u,hu⟩ := hdiff
  have hzero : C x (u-χ u • b₀)=0 := by rw [map_sub,map_smul,hx' u,sub_self]
  have hOrth := (orthog_of_product_zero g hzero z b₀).1
  rw [map_sub,map_smul,hz' u,←sub_smul,inner_smul_right] at hOrth
  have hRef := (mul_eq_zero.mp hOrth).resolve_left (sub_ne_zero.mpr (Ne.symm hu))
  rw [hf,hRef,mul_zero]

#print axioms crossed_gram_joint_eigenspace_factorization

/-- If the actual slices lie in the same reference image, the
regularizing operators exist canonically and give a full decomposition. -/
theorem crossed_gram_common_image_joint_factorization
    {V B E E' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : V →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : V → B → E')
    (g : CrossGram (fun x y => C x y) Cp)
    (b₀ : B) (hZ : Function.Injective (C.flip b₀))
    (hContain : ∀ b x, C x b ∈ LinearMap.range (C.flip b₀)) :
    ∃ T : B → Module.End ℂ V,
      (∀ b x, C (T b x) b₀=C x b) ∧
      (⨆ χ : B → ℂ, ⨅ b, (T b).eigenspace (χ b)) = ⊤ ∧
      (∀ χ ψ : B → ℂ, ∀ x z : V, (∀ b, T b x=χ b • x) → (∀ b, T b z=ψ b • z) →
        (∀ b c, inner (𝕜:=ℂ) (C x b) (C z c) =
          star (χ b) * ψ c * inner (𝕜:=ℂ) (C x b₀) (C z b₀)) ∧
        (χ ≠ ψ → ∀ b c, inner (𝕜:=ℂ) (C x b) (C z c)=0)) := by
  let R := LinearMap.range (C.flip b₀)
  let Z : V ≃ₗ[ℂ] R := LinearEquiv.ofInjective (C.flip b₀) hZ
  let T (b : B) : Module.End ℂ V :=
    Z.symm.toLinearMap.comp ((C.flip b).codRestrict R (hContain b))
  have hT (b : B) (x : V) : C (T b x) b₀=C x b :=
    congrArg Subtype.val (Z.apply_symm_apply (⟨C x b,hContain b x⟩ : R))
  exact ⟨T,hT,crossed_gram_regularized_joint_eigenspaces_span C Cp g b₀ T hZ hT,
    fun χ ψ x z hx hz => crossed_gram_joint_eigenspace_factorization C Cp g b₀ T hT χ ψ x z hx hz⟩

#print axioms crossed_gram_common_image_joint_factorization
end PPTRank
