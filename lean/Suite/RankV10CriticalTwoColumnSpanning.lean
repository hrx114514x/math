import Suite.RankV10FiniteGramKernels
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

namespace PPTRank
open Module.End
open scoped InnerProductSpace

/-- For a regular two-column critical pencil, the clean derivative property
eliminates every nontrivial Jordan chain. The saturated product-zero first
directions therefore span in all first dimensions, without Chern theory. -/
theorem clean_regular_two_column_pencil_spanning
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V)
    (hclean : ∀ μ : ℂ, Disjoint (LinearMap.ker (T-μ • 1))
      (LinearMap.range (T-μ • 1))) :
    (⨆ μ : ℂ, T.eigenspace μ) = ⊤ := by
  have hn (μ : ℂ) (k : ℕ) : LinearMap.ker ((T-μ • 1)^k) ≤
      LinearMap.ker (T-μ • 1) := by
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
      have h1 : (T-μ • 1) v ∈ LinearMap.ker ((T-μ • 1)^k) := hv
      have h2 : (T-μ • 1) v ∈ LinearMap.ker (T-μ • 1) := ih h1
      have h3 : (T-μ • 1) v ∈ LinearMap.range (T-μ • 1) := ⟨v,rfl⟩
      exact Submodule.disjoint_def.mp (hclean μ) _ h2 h3
  have hμ (μ : ℂ) : T.maxGenEigenspace μ ≤ T.eigenspace μ := by
    intro x hx
    obtain ⟨k,hk⟩ := mem_genEigenspace_top.mp hx
    rw [eigenspace,genEigenspace_one]
    exact hn μ k hk
  apply top_unique
  rw [← T.iSup_maxGenEigenspace_eq_top]
  exact iSup_mono hμ

/-- Orthogonality of the two derivative images is sufficient for the
Jordan criterion, not positivity, counting or a rank-one kernel bound. -/
theorem orthogonal_regular_two_column_pencil_spanning
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V)
    (horth : ∀ μ : ℂ, ∀ x z : V, (T-μ • 1) x=0 →
      inner (𝕜:=ℂ) x ((T-μ • 1) z)=0) :
    (⨆ μ : ℂ, T.eigenspace μ) = ⊤ := by
  apply clean_regular_two_column_pencil_spanning T
  intro μ
  rw [Submodule.disjoint_def]
  rintro _ hx ⟨z,rfl⟩
  exact inner_self_eq_zero.mp (horth μ _ z hx)

#print axioms clean_regular_two_column_pencil_spanning
#print axioms orthogonal_regular_two_column_pencil_spanning

/-- Finitely many projective first-zero directions and no common
kernel force at least one injective slice in the affine chart. -/
theorem finite_hit_two_column_pencil_has_regular_slice
    {V I : Type*} [AddCommGroup V] [Module ℂ V] [Finite I]
    (U W : Module.End ℂ V) (v : I → V)
    (hv : ∀ i, v i ≠ 0)
    (hFull : ∀ x, U x=0 → W x=0 → x=0)
    (hHit : ∀ t : ℂ, ¬ Function.Injective (U+t • W) →
      ∃ i : I, (U+t • W) (v i)=0) :
    ∃ t : ℂ, Function.Injective (U+t • W) := by
  classical
  by_contra! hh
  choose i hi using fun t => hHit t (hh t)
  have hinj : Function.Injective i := by
    intro s t h
    have hs := hi s
    have ht := hi t
    rw [← h] at ht
    change U (v (i s))+s • W (v (i s))=0 at hs
    change U (v (i s))+t • W (v (i s))=0 at ht
    have hSW : s • W (v (i s))=t • W (v (i s)) :=
      add_left_cancel (hs.trans ht.symm)
    apply Classical.byContradiction
    intro hst
    have hw : W (v (i s))=0 := by
      have hz : (s-t) • W (v (i s))=0 := by rw [sub_smul,hSW,sub_self]
      exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hst)
    have hu : U (v (i s))=0 := by simpa [hw] using hs
    exact hv _ (hFull _ hu hw)
  letI : Finite ℂ := Finite.of_injective i hinj
  exact not_finite ℂ

#print axioms finite_hit_two_column_pencil_has_regular_slice

/-- Exact two-column critical spanning in arbitrary finite first dimension.
The affine finite-node data force a regular chart. Orthogonality in the
original coordinates gives the clean derivative test on that chart. -/
theorem critical_two_column_zero_directions_span_of_finite_hits
    {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Finite I] (U W : Module.End ℂ V) (v : I → V)
    (hv : ∀ i, v i ≠ 0)
    (hFull : ∀ x, U x=0 → W x=0 → x=0)
    (hHit : ∀ t : ℂ, ¬ Function.Injective (U+t • W) →
      ∃ i : I, (U+t • W) (v i)=0)
    (horth : ∀ (a b : ℂ) (x z : V), (a • U+b • W) x = 0 →
      inner (𝕜:=ℂ) (U x) ((a • U+b • W) z)=0 ∧
      inner (𝕜:=ℂ) (W x) ((a • U+b • W) z)=0) :
    (⨆ p : {p : ℂ × ℂ // p ≠ 0}, LinearMap.ker (p.1.1 • U+p.1.2 • W)) = ⊤ := by
  classical
  obtain ⟨t,ht⟩ := finite_hit_two_column_pencil_has_regular_slice U W v hv hFull hHit
  let L := U+t • W
  let Z : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective L
    ⟨ht,LinearMap.surjective_of_injective ht⟩
  let T : Module.End ℂ V := Z.symm.toLinearMap.comp W
  have hZT (μ : ℂ) (x : V) : Z ((T-μ • 1) x) = (-(μ) • U+(1-μ*t) • W) x := by
    have hl : Z x = U x+t • W x := rfl
    have hTw : Z (T x) = W x := Z.apply_symm_apply _
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,hTw,hl,
      LinearMap.add_apply,neg_smul,sub_smul,one_smul,mul_smul,smul_add]
    abel_nf
    simp only [LinearMap.smul_apply]
    abel
  have hclean (μ : ℂ) : Disjoint (LinearMap.ker (T-μ • 1)) (LinearMap.range (T-μ • 1)) := by
    rw [Submodule.disjoint_def]
    rintro x hx ⟨z,hz⟩
    have hx' : (-(μ) • U+(1-μ*t) • W) x=0 := by rw [←hZT]; exact (map_eq_zero_iff Z Z.injective).mpr hx
    obtain ⟨hu,hw⟩ := horth (-(μ)) (1-μ*t) x z hx'
    rw [←hZT,hz] at hu hw
    have hzz : inner (𝕜:=ℂ) (Z x) (Z x)=0 := by
      change inner (𝕜:=ℂ) (U x+t • W x) (Z x)=0
      rw [inner_add_left,inner_smul_left,hu,hw,mul_zero,add_zero]
    exact (map_eq_zero_iff Z Z.injective).mp (inner_self_eq_zero.mp hzz)
  have hSpan := clean_regular_two_column_pencil_spanning T hclean
  apply top_unique
  rw [←hSpan]
  apply iSup_le
  intro μ x hx
  let p : {p : ℂ × ℂ // p ≠ 0} := ⟨(-(μ),1-μ*t),fun h => by
    have h0 : -(μ)=0 := congrArg Prod.fst h
    have h1 : 1-μ*t=0 := congrArg Prod.snd h
    simp [neg_eq_zero.mp h0] at h1⟩
  apply le_iSup (fun p : {p : ℂ × ℂ // p ≠ 0} => LinearMap.ker (p.1.1 • U+p.1.2 • W)) p
  rw [eigenspace,genEigenspace_one] at hx
  change (-(μ) • U+(1-μ*t) • W) x = 0
  rw [←hZT]
  exact (map_eq_zero_iff Z Z.injective).mpr hx

#print axioms critical_two_column_zero_directions_span_of_finite_hits

/-- The actual crossed-Gram b=2 case needs no assumed finite-node list:
the existing finite-kernel theorem supplies it. -/
theorem crossed_gram_two_column_zero_directions_span_no_kernel_bound
    {V E' : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : V →ₗ[ℂ] (ℂ × ℂ) →ₗ[ℂ] V)
    (Cp : V → (ℂ × ℂ) → E')
    (g : CrossGram (fun x y => C x y) Cp)
    (full : ∀ x, (∀ b, C x b = 0) → x = 0) :
    (⨆ p : {p : ℂ × ℂ // p ≠ 0}, LinearMap.ker (C.flip p.1)) = ⊤ := by
  classical
  let U := C.flip ((1,0) : ℂ × ℂ)
  let W := C.flip ((0,1) : ℂ × ℂ)
  have hUW (a b : ℂ) : a • U+b • W = C.flip (a,b) := by
    change a • C.flip (1,0)+b • C.flip (0,1) = _
    rw [←map_smul,←map_smul,←map_add]
    simp
  have hfinite := crossed_gram_first_kernels_finite C Cp g
  let I := {K : Submodule ℂ V // K ∈ Set.range (fun b => LinearMap.ker (C.flip b)) ∧ K ≠ ⊥}
  have hI : Set.Finite {K : Submodule ℂ V | K ∈ Set.range (fun b => LinearMap.ker (C.flip b)) ∧ K ≠ ⊥} :=
    hfinite.subset (fun _ h => h.1)
  letI : Finite I := hI
  have hnon (i : I) : ∃ x : i.1, x ≠ 0 := by
    obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff _).mp i.2.2
    exact ⟨⟨x,hx⟩,fun h => hx0 (congrArg Subtype.val h)⟩
  choose v hv using hnon
  have hF (x : V) (hx : U x=0) (hy : W x=0) : x=0 := by
    apply full
    rintro ⟨a,b⟩
    change (C.flip (a,b)) x=0
    rw [←hUW]
    simp [hx,hy]
  have hHit (t : ℂ) (ht : ¬Function.Injective (U+t • W)) :
      ∃ i : I, (U+t • W) (v i : V)=0 := by
    let K := LinearMap.ker (C.flip ((1,t) : ℂ × ℂ))
    have hh := hUW 1 t
    rw [one_smul] at hh
    have hK : K ≠ ⊥ := by
      intro h
      apply ht
      apply LinearMap.ker_eq_bot.mp
      rwa [hh]
    let i : I := ⟨K,⟨(1,t),rfl⟩,hK⟩
    refine ⟨i,?_⟩
    rw [hh]
    exact (v i).2
  have hO (a b : ℂ) (x z : V) (hx : (a • U+b • W) x=0) :
      inner (𝕜:=ℂ) (U x) ((a • U+b • W) z)=0 ∧
      inner (𝕜:=ℂ) (W x) ((a • U+b • W) z)=0 := by
    rw [hUW a b] at hx ⊢
    exact ⟨(orthog_of_product_zero g hx z (1,0)).1,(orthog_of_product_zero g hx z (0,1)).1⟩
  have hSp := critical_two_column_zero_directions_span_of_finite_hits U W (fun i => (v i:V))
    (fun i H => hv i (Subtype.ext H)) hF hHit hO
  simpa only [hUW] using hSp

#print axioms crossed_gram_two_column_zero_directions_span_no_kernel_bound

/-- Actual b=2 critical spanning across different first and output
spaces. Equality of their dimensions provides the coordinate transport. -/
theorem crossed_gram_critical_second_dimension_two_spanning_no_kernel_bound
    {A B E E' : Type}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E)
    (Cp : A → B → E')
    (g : CrossGram (fun x y => C x y) Cp)
    (hB : Module.finrank ℂ B = 2)
    (hCrit : Module.finrank ℂ A = Module.finrank ℂ E)
    (full : ∀ x, (∀ b, C x b = 0) → x = 0) :
    (⨆ p : {p : B // p ≠ 0}, LinearMap.ker (C.flip p.1)) = ⊤ := by
  classical
  let e : E ≃ₗ[ℂ] A := LinearEquiv.ofFinrankEq _ _ hCrit.symm
  let f : (ℂ × ℂ) ≃ₗ[ℂ] B := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod,Module.finrank_self,hB])
  let D : E →ₗ[ℂ] (ℂ × ℂ) →ₗ[ℂ] E :=
    { toFun := fun x => (C (e x)).comp f.toLinearMap
      map_add' := fun x y => LinearMap.ext fun z => by simp
      map_smul' := fun c x => LinearMap.ext fun z => by simp }
  let Dp (x : E) (y : ℂ × ℂ) := Cp (e x) (f y)
  have gd : CrossGram (fun x y => D x y) Dp := fun x z y w => g (e x) (e z) (f y) (f w)
  have fd (x : E) (hx : ∀ b, D x b=0) : x=0 := by
    apply e.injective
    rw [map_zero]
    exact full (e x) fun b => by simpa [D] using hx (f.symm b)
  have hdy (b : ℂ × ℂ) :
      Submodule.map e.toLinearMap (LinearMap.ker (D.flip b)) =
      LinearMap.ker (C.flip (f b)) := by
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro ha
      exact ⟨e.symm a,by change C (e (e.symm a)) (f b)=0; rw [e.apply_symm_apply]; exact ha,e.apply_symm_apply _⟩
  have hD : (⨆ p : {p : ℂ × ℂ // p ≠ 0}, LinearMap.ker (D.flip p.1)) = ⊤ :=
    crossed_gram_two_column_zero_directions_span_no_kernel_bound D Dp gd fd
  have hh : Submodule.map e.toLinearMap (⊤ : Submodule ℂ E) = ⊤ := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  apply top_unique
  rw [←hh,←hD,Submodule.map_iSup]
  apply iSup_le
  intro p
  rw [hdy]
  exact le_iSup (fun p : {p : B // p ≠ 0} => LinearMap.ker (C.flip p.1))
    ⟨f p.1,fun h => p.2 (f.injective (h.trans (map_zero f).symm))⟩

#print axioms crossed_gram_critical_second_dimension_two_spanning_no_kernel_bound
end PPTRank
