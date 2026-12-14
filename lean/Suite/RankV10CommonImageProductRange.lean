import Suite.RankV10CommonImageJointFactorization
import Suite.RankV10ProductFreeRankOne

namespace PPTRank
open Module.End
open scoped InnerProductSpace

/-- One actual joint component yields a unit Gram row factoring on
all first inputs, not merely vectors in its particular eigenspace. -/
theorem crossed_gram_common_image_yields_unit_product_row
    {V B E E' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : V →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : V → B → E')
    (g : CrossGram (fun x y => C x y) Cp)
    (b₀ : B) (hZ : Function.Injective (C.flip b₀))
    (hContain : ∀ b x, C x b ∈ LinearMap.range (C.flip b₀)) :
    ∃ (u : E) (l : V →ₗ[ℂ] ℂ) (r : B →ₗ[ℂ] ℂ),
      inner (𝕜:=ℂ) u u=1 ∧ l ≠ 0 ∧ r b₀=1 ∧
      ∀ a b, inner (𝕜:=ℂ) u (C a b)=l a*r b := by
  classical
  obtain ⟨T,hT,hspan,hfactor⟩ := crossed_gram_common_image_joint_factorization C Cp g b₀ hZ hContain
  let J (χ : B → ℂ) := ⨅ b, (T b).eigenspace (χ b)
  have hJ : ∃ χ, J χ ≠ ⊥ := by
    by_contra! H
    exact top_ne_bot (hspan.symm.trans (iSup_eq_bot.mpr H))
  obtain ⟨χ,hχ⟩ := hJ
  obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff _).mp hχ
  have hxe (b : B) : T b x=χ b • x := by
    have he : x ∈ (T b).eigenspace (χ b) := (iInf_le (fun c : B => (T c).eigenspace (χ c)) b) hx
    rw [eigenspace,genEigenspace_one] at he
    exact sub_eq_zero.mp he
  have hχ0 : χ b₀=1 := by
    have H : T b₀ x=x := hZ (hT b₀ x)
    have HH : (χ b₀-1) • x=0 := by rw [sub_smul,one_smul,←hxe,H,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp HH).resolve_right hx0)
  let v := C x b₀
  have hv : v ≠ 0 := fun h => hx0 (hZ (by simpa only [map_zero] using h))
  let t : ℂ := ((‖v‖:ℝ):ℂ)⁻¹
  let u := t • v
  have ht : t ≠ 0 := inv_ne_zero (by exact_mod_cast (norm_ne_zero_iff.mpr hv))
  have hu : ‖u‖=1 := by
    dsimp only [u,t]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have huv : inner (𝕜:=ℂ) u v ≠ 0 := by
    change inner (𝕜:=ℂ) (t • v) v ≠ 0
    rw [inner_smul_left]
    exact mul_ne_zero (by simpa only [starRingEnd_apply,star_ne_zero] using ht)
      (fun H => hv (inner_self_eq_zero.mp H))
  let l : V →ₗ[ℂ] ℂ := (innerSL ℂ u).toLinearMap.comp (C.flip b₀)
  let r : B →ₗ[ℂ] ℂ := (l x)⁻¹ • (innerSL ℂ u).toLinearMap.comp (C x)
  have hlx : l x ≠ 0 := huv
  have hl : l ≠ 0 := fun H => hlx (by rw [H,LinearMap.zero_apply])
  have hr (b : B) : r b=χ b := by
    have hxb : C x b=χ b • C x b₀ := by rw [←hT b x,hxe b,map_smul,LinearMap.smul_apply]
    change (l x)⁻¹ * inner (𝕜:=ℂ) u (C x b)=χ b
    rw [hxb,inner_smul_right]
    change (l x)⁻¹ * (χ b * l x)=χ b
    rw [mul_comm (χ b),←mul_assoc,inv_mul_cancel₀ hlx,one_mul]
  refine ⟨u,l,r,by rw [inner_self_eq_norm_sq_to_K,hu]; norm_num,hl,(hr _).trans hχ0,?_⟩
  intro a b
  let F : V →ₗ[ℂ] ℂ := (innerSL ℂ u).toLinearMap.comp (C.flip b) - (χ b) • l
  have hker : (⊤ : Submodule ℂ V) ≤ LinearMap.ker F := by
    rw [←hspan]
    apply iSup_le
    intro ψ z hz
    have hze (c : B) : T c z=ψ c • z := by
      have he : z ∈ (T c).eigenspace (ψ c) := (iInf_le (fun d : B => (T d).eigenspace (ψ d)) c) hz
      rw [eigenspace,genEigenspace_one] at he
      exact sub_eq_zero.mp he
    change inner (𝕜:=ℂ) u (C z b) - χ b * inner (𝕜:=ℂ) u (C z b₀)=0
    change inner (𝕜:=ℂ) (t • C x b₀) (C z b) -
      χ b * inner (𝕜:=ℂ) (t • C x b₀) (C z b₀)=0
    simp only [inner_smul_left]
    obtain ⟨hf,ho⟩ := hfactor χ ψ x z hxe hze
    by_cases h : χ=ψ
    · rw [hf b₀ b,hχ0,star_one,one_mul,←h]
      ring
    · rw [ho h b₀ b,ho h b₀ b₀]
      simp
  have hk : F a=0 := hker (Submodule.mem_top : a ∈ (⊤ : Submodule ℂ V))
  change inner (𝕜:=ℂ) u (C a b) - χ b*l a=0 at hk
  rw [hr,mul_comm]
  exact sub_eq_zero.mp hk

#print axioms crossed_gram_common_image_yields_unit_product_row

/-- A genuine common-image crossed realization cannot be product-free:
the literal positive matrix has a nonzero product vector in its range. -/
theorem crossed_gram_common_image_forces_product_in_matrix_range
    {V B E E' I J : Type*} [Fintype I] [Fintype J]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : V →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : V → B → E')
    (g : CrossGram (fun x y => C x y) Cp)
    (b₀ : B) (hZ : Function.Injective (C.flip b₀))
    (hContain : ∀ b x, C x b ∈ LinearMap.range (C.flip b₀))
    (e : Basis I ℂ V) (f : Basis J ℂ B) (M : Matrix (I × J) (I × J) ℂ)
    (hM : M=actualGramMatrix (fun p : I × J => C (e p.1) (f p.2))) :
    ∃ (q : I → ℂ) (r : J → ℂ),
      (fun p : I × J => q p.1*r p.2) ≠ 0 ∧
      (fun p : I × J => q p.1*r p.2) ∈ LinearMap.range M.mulVecLin := by
  classical
  obtain ⟨u,l,r,hu,hl,hr,hrow⟩ :=
    crossed_gram_common_image_yields_unit_product_row C Cp g b₀ hZ hContain
  have ha : ∃ i, l (e i) ≠ 0 := by
    by_contra! h
    exact hl (e.ext fun i => by simpa only [LinearMap.zero_apply] using h i)
  have hb : ∃ j, r (f j) ≠ 0 := by
    by_contra! h
    have h0 : r=0 := f.ext fun i => by simpa only [LinearMap.zero_apply] using h i
    rw [h0,LinearMap.zero_apply] at hr
    exact zero_ne_one hr
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have ⟨hnz,hmem⟩ := abstract_product_row_forces_product_in_range
    (fun i j => C (e i) (f j)) M hM u hu (fun i => l (e i)) (fun j => r (f j))
    (fun i j => hrow (e i) (f j)) ⟨i,j,mul_ne_zero hi hj⟩
  exact ⟨fun i => star (l (e i)),fun j => star (r (f j)),hnz,hmem⟩

#print axioms crossed_gram_common_image_forces_product_in_matrix_range
end PPTRank
