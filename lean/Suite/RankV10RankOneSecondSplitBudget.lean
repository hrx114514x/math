import Suite.RankV10NumericalProductFreeSlices
import Suite.RankCompression

open scoped InnerProductSpace
namespace PPTRank

/-- A true rank-one second slice splits a single Gram dimension on
a complementary second hyperplane. This is the geometric equality
underlying the manuscript's deletion of pure second summands. -/
theorem rank_one_second_slice_exact_gram_and_second_dimension_drop
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (b₀ : B) (hrank : Module.finrank ℂ (LinearMap.range (C.flip b₀)) = 1) :
    ∃ (R : Submodule ℂ B),
      b₀ ∉ R ∧ Module.finrank ℂ R + 1 = Module.finrank ℂ B ∧
      Disjoint (gramSpan C ⊤ R) (gramSpan C ⊤ (Submodule.span ℂ {b₀})) ∧
      gramSpan C ⊤ R ⊔ gramSpan C ⊤ (Submodule.span ℂ {b₀}) = gramSpan C ⊤ ⊤ ∧
      Module.finrank ℂ (gramSpan C ⊤ R) + 1 = Module.finrank ℂ (gramSpan C ⊤ ⊤) := by
  let T := C.flip b₀
  have hne : LinearMap.range T ≠ ⊥ := by
    intro h
    change Module.finrank ℂ (LinearMap.range T) = 1 at hrank
    rw [h,finrank_bot] at hrank
    omega
  have hA : ∃ a : A, T a ≠ 0 := by
    obtain ⟨y,⟨a,rfl⟩,hy⟩ := (Submodule.ne_bot_iff _).mp hne
    exact ⟨a,hy⟩
  obtain ⟨a₀,ha₀⟩ := hA
  let v := T a₀
  let v₀ : LinearMap.range T := ⟨v,⟨a₀,rfl⟩⟩
  have hv : v ≠ 0 := ha₀
  have hv₀ : v₀ ≠ 0 := fun hz => hv (congrArg Subtype.val hz)
  have hv' (a : A) : ∃ c : ℂ, c • v = T a := by
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' v₀ hv₀).mp hrank
      (⟨T a,⟨a,rfl⟩⟩ : LinearMap.range T)
    exact ⟨c,congrArg Subtype.val hc⟩
  let r := (innerSL ℂ v).toLinearMap.comp (C a₀)
  let R := LinearMap.ker r
  have hvv : inner (𝕜:=ℂ) v v ≠ 0 := fun h => hv (inner_self_eq_zero.mp h)
  have hr0 : r b₀ ≠ 0 := hvv
  have hSurj : Function.Surjective r := by
    intro c
    refine ⟨(c*(r b₀)⁻¹) • b₀,?_⟩
    rw [map_smul,smul_eq_mul,mul_assoc,inv_mul_cancel₀ hr0,mul_one]
  have hdR : Module.finrank ℂ R+1=Module.finrank ℂ B := by
    have H := r.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hSurj,finrank_top,Module.finrank_self,add_comm] at H
    exact H
  have hOrth (a : A) (b : B) (hb : b ∈ R) : inner (𝕜:=ℂ) v (C a b)=0 := by
    obtain ⟨c,hc⟩ := hv' a
    have hz : C (a-c • a₀) b₀=0 := by
      simp only [map_sub C,map_smul C,LinearMap.sub_apply,LinearMap.smul_apply]
      change T a-c • v=0
      rw [hc,sub_self]
    have ho := (orthog_of_product_zero g hz a₀ b).1
    change inner (𝕜:=ℂ) (C (a-c • a₀) b) v=0 at ho
    have hh : inner (𝕜:=ℂ) v (C (a-c • a₀) b)=0 := by
      rw [←inner_conj_symm,ho,starRingEnd_apply,star_zero]
    have hb0 : inner (𝕜:=ℂ) v (C a₀ b)=0 := hb
    simpa only [map_sub C,map_smul C,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_right,
      inner_smul_right,hb0,mul_zero,sub_zero] using hh
  let L := Submodule.span ℂ ({b₀} : Set B)
  let G := gramSpan C ⊤ R
  let F := gramSpan C ⊤ L
  have hF : F = LinearMap.range T := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,_,b,hb,rfl⟩
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
      exact ⟨c • a,by simp [T,map_smul]⟩
    · rintro _ ⟨a,rfl⟩
      exact Submodule.subset_span ⟨a,Submodule.mem_top,b₀,Submodule.subset_span (by simp),rfl⟩
  have hd : Disjoint G F := by
    let k := (innerSL ℂ v).toLinearMap
    have hk : G ≤ LinearMap.ker k := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,_,b,hb,rfl⟩
      exact hOrth a b hb
    rw [hF,Submodule.disjoint_def]
    rintro _ hg ⟨a,rfl⟩
    obtain ⟨c,hc⟩ := hv' a
    have hh : inner (𝕜:=ℂ) v (T a)=0 := hk hg
    rw [←hc,inner_smul_right] at hh
    rw [←hc,(mul_eq_zero.mp hh).resolve_right hvv,zero_smul]
  have hSup : G ⊔ F = gramSpan C ⊤ ⊤ := by
    apply le_antisymm (sup_le (gramSpan_mono C le_rfl le_top) (gramSpan_mono C le_rfl le_top))
    apply Submodule.span_le.mpr
    rintro _ ⟨a,_,b,_,rfl⟩
    let c := r b / r b₀
    have hc : c*r b₀=r b := div_mul_cancel₀ _ hr0
    have hbR : b-c • b₀ ∈ R := by
      change r (b-c • b₀)=0
      rw [map_sub,map_smul,smul_eq_mul,hc,sub_self]
    have hcr : C a (b-c • b₀) ∈ G := Submodule.subset_span ⟨a,Submodule.mem_top,_,hbR,rfl⟩
    have hcl : C a (c • b₀) ∈ F :=
      Submodule.subset_span ⟨a,Submodule.mem_top,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,hcr,_,hcl,?_⟩
    rw [←map_add,sub_add_cancel]
  refine ⟨R,hr0,hdR,hd,hSup,?_⟩
  have H := Submodule.finrank_sup_add_finrank_inf_eq G F
  rw [hSup,hd.eq_bot,finrank_bot,add_zero,hF,hrank] at H
  exact H.symm

#print axioms rank_one_second_slice_exact_gram_and_second_dimension_drop

/-- Removing the rank-one orthogonal second summand preserves surplus
exactly when the original compression uses its full second support. -/
theorem rank_one_second_slice_removal_preserves_actual_surplus
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (full : zeroFiber C ⊤ = ⊥)
    (b₀ : B) (hrank : Module.finrank ℂ (LinearMap.range (C.flip b₀)) = 1) :
    ∃ R : Submodule ℂ B, b₀ ∉ R ∧ Module.finrank ℂ R+1=Module.finrank ℂ B ∧
      let D := (LinearMap.domRestrict' R).comp C
      zeroFiber D ⊤ = ⊥ ∧
      Module.finrank ℂ (gramSpan D ⊤ ⊤)+1=Module.finrank ℂ (gramSpan C ⊤ ⊤) ∧
      surplus D ⊤ = surplus C ⊤ := by
  obtain ⟨R,hb,hsecond,hdisj,hsup,hRank⟩ :=
    rank_one_second_slice_exact_gram_and_second_dimension_drop C Cp g b₀ hrank
  let D := (LinearMap.domRestrict' R).comp C
  have hDzero : zeroFiber D ⊤ = ⊥ := by
    refine le_antisymm (fun b h => ?_) bot_le
    have hb : (b:B) ∈ zeroFiber C ⊤ := mem_zeroFiber.mpr fun a ha => mem_zeroFiber.mp h a ha
    rw [full] at hb
    have hb0 : (b:B)=0 := by simpa using hb
    simpa only [Submodule.mem_bot] using (Subtype.ext hb0 : b=0)
  have hspan : gramSpan D ⊤ ⊤=gramSpan C ⊤ R := by
    unfold gramSpan
    congr 1
    ext z
    constructor
    · rintro ⟨a,ha,b,_,rfl⟩
      exact ⟨a,ha,b,b.2,rfl⟩
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨a,ha,⟨b,hb⟩,Submodule.mem_top,rfl⟩
  have hR : Module.finrank ℂ (gramSpan D ⊤ ⊤)+1=Module.finrank ℂ (gramSpan C ⊤ ⊤) :=
    hspan.symm ▸ hRank
  refine ⟨R,hb,hsecond,hDzero,hR,?_⟩
  unfold surplus localRankB
  rw [hDzero,full,finrank_bot,finrank_bot]
  change Module.finrank ℂ (gramSpan D ⊤ ⊤)- (Module.finrank ℂ R-0) =
    Module.finrank ℂ (gramSpan C ⊤ ⊤)-(Module.finrank ℂ B-0)
  simp only [Nat.sub_zero]
  omega

#print axioms rank_one_second_slice_removal_preserves_actual_surplus

/-- The rank-one second summand can remove at most one first local
dimension after passing to the remaining second hyperplane. -/
theorem rank_one_second_hyperplane_first_support_budget
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E)
    (hfull : ∀ a, (∀ b, C a b=0) → a=0)
    (b₀ : B) (hrank : Module.finrank ℂ (LinearMap.range (C.flip b₀)) = 1)
    (R : Submodule ℂ B) (hR : Module.finrank ℂ R+1=Module.finrank ℂ B) (hb : b₀ ∉ R) :
    let D := (LinearMap.domRestrict' R).comp C
    let K := zeroFiber D.flip ⊤
    Module.finrank ℂ K ≤ 1 ∧ Module.finrank ℂ A ≤ Module.finrank ℂ (A ⧸ K)+1 := by
  let D := (LinearMap.domRestrict' R).comp C
  let K := zeroFiber D.flip ⊤
  let L := Submodule.span ℂ ({b₀} : Set B)
  have hb0 : b₀ ≠ 0 := fun he => hb (he.symm ▸ Submodule.zero_mem _)
  have hdisj : Disjoint R L := by
    rw [Submodule.disjoint_def]
    intro b hR' hL
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hL
    by_cases h : c=0
    · simp [h]
    · exact False.elim (hb ((R.smul_mem_iff h).mp hR'))
  have hs : R ⊔ L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hd := Submodule.finrank_sup_add_finrank_inf_eq R L
    rw [hdisj.eq_bot,finrank_bot,add_zero,finrank_span_singleton hb0,hR] at hd
    exact hd
  let T := (C.flip b₀).comp K.subtype
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm (fun x hx => ?_) bot_le
    have ht : C (x:A) b₀=0 := hx
    have hx0 : (x:A)=0 := by
      apply hfull
      intro b
      obtain ⟨y,hy,z,hz,hb'⟩ := Submodule.mem_sup.mp (hs.symm ▸ (Submodule.mem_top : b ∈ (⊤ : Submodule ℂ B)))
      have hy0 : C (x:A) y=0 := mem_zeroFiber.mp x.2 (⟨y,hy⟩:R) Submodule.mem_top
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [←hb',map_add,map_smul,hy0,ht,smul_zero,add_zero]
    simpa only [Submodule.mem_bot] using (Subtype.ext hx0 : x=0)
  have hle : LinearMap.range T ≤ LinearMap.range (C.flip b₀) := by
    rintro _ ⟨a,rfl⟩
    exact ⟨a,rfl⟩
  have h := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj,hrank] at h
  have hdim := Submodule.finrank_quotient_add_finrank K
  change Module.finrank ℂ K ≤ 1 ∧ Module.finrank ℂ A ≤ Module.finrank ℂ (A ⧸ K)+1
  exact ⟨h,by omega⟩

#print axioms rank_one_second_hyperplane_first_support_budget
end PPTRank
