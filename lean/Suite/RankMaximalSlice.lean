import Suite.RankCompression
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace PPTRank
open Filter Set
open scoped Topology

/-- Kernel of a maximum-rank slice is exactly the unused second directions.
Use openness of independence to replace the manuscript's differentiation
of moving kernels: append the nonzero orthogonal vector C(a,y) at t = 0;
for t ≠ 0 it lies in the perturbed slice because C(x+t a,y)=t C(a,y).
This proves the maximal-slice part of complex-completion and rank-bound. -/
theorem maximal_slice_kernel_is_global
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (C' : A → B → E')
    (gram : CrossGram (fun x y => C x y) C') (x : A)
    (hmax : ∀ a, Module.finrank ℂ (LinearMap.range (C a)) ≤
      Module.finrank ℂ (LinearMap.range (C x))) :
    ∀ y, C x y = 0 → ∀ a, C a y = 0 := by
  classical
  intro y hy a
  by_contra hnon
  let S := LinearMap.range (C x)
  let r := Module.finrank ℂ S
  let b := Module.finBasis ℂ S
  have image (i : Fin r) : ∃ w, C x w = (b i : E) := (b i).property
  choose w hw using image
  have li : LinearIndependent ℂ (fun i => C x (w i)) := by
    have h := b.linearIndependent.map' S.subtype S.ker_subtype
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, hw] using h
  have hnot : C a y ∉ Submodule.span ℂ (Set.range (fun i => C x (w i))) := by
    have hle : Submodule.span ℂ (Set.range (fun i => C x (w i))) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨w i,rfl⟩
    intro hz
    obtain ⟨z,hz⟩ := hle hz
    have he := (orthog_of_product_zero gram hy a z).1
    rw [hz] at he
    exact hnon ((@inner_self_eq_zero ℂ _ _ _ _).mp he)
  let f (t : ℝ) : Fin (r+1) → E :=
    Fin.cons (C a y) (fun i => C x (w i) + (t : ℂ) • C a (w i))
  have li0 : LinearIndependent ℂ (f 0) := by
    have hh := (linearIndependent_fin_cons (K := ℂ)).mpr ⟨li, hnot⟩
    simpa [f] using hh
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [f] using (continuous_const : Continuous (fun _ : ℝ => C a y))
    · simp only [f, Fin.cons_succ]
      fun_prop
  have hopen : IsOpen {t | LinearIndependent ℂ (f t)} :=
    isOpen_setOf_linearIndependent.preimage hc
  have hm : {t | LinearIndependent ℂ (f t)} ∈ 𝓝 (0 : ℝ) := hopen.mem_nhds li0
  obtain ⟨t,ht,hli⟩ : ∃ t : ℝ, 0 < t ∧ LinearIndependent ℂ (f t) := by
    have area : ({t | LinearIndependent ℂ (f t)} ∩ Set.Ioi 0).Nonempty :=
      nhdsWithin_neBot.mp (nhdsGT_neBot (0 : ℝ)) hm
    obtain ⟨t, ht, ht'⟩ := area
    exact ⟨t,ht',ht⟩
  let T := LinearMap.range (C (x + (t : ℂ) • a))
  have htf : ∀ i, f t i ∈ T := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨(t : ℂ)⁻¹ • y, ?_⟩
      change C (x + (t : ℂ) • a) ((t : ℂ)⁻¹ • y) = C a y
      rw [map_smul, map_add C, map_smul C, LinearMap.add_apply, LinearMap.smul_apply,
        hy, zero_add, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt ht)), one_smul]
    · exact ⟨w j, by simp [f, map_add, map_smul]⟩
  have hr := finrank_span_eq_card hli
  have hr' : Submodule.span ℂ (Set.range (f t)) ≤ T := Submodule.span_le.mpr (Set.range_subset_iff.mpr htf)
  have hle := Submodule.finrank_mono hr'
  rw [hr, Fintype.card_fin] at hle
  have hh := hmax (x + (t : ℂ) • a)
  change Module.finrank ℂ T ≤ r at hh
  omega

/-- If every second direction is used, there exists an injective slice.
No low-rank PPT classification or geometric dimension premise is used. -/
theorem exists_injective_ppt_slice
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (C' : A → B → E')
    (gram : CrossGram (fun x y => C x y) C')
    (used : ∀ y, (∀ a, C a y = 0) → y = 0) :
    ∃ x, Function.Injective (C x) := by
  classical
  let p (k : ℕ) := ∃ x, Module.finrank ℂ (LinearMap.range (C x)) = k
  let N := Module.finrank ℂ E
  have hp : p (Nat.findGreatest p N) :=
    Nat.findGreatest_spec (P := p) (n := N) (Submodule.finrank_le (LinearMap.range (C 0))) ⟨0,rfl⟩
  obtain ⟨x,hx⟩ := hp
  have hx' (a : A) : Module.finrank ℂ (LinearMap.range (C a)) ≤
      Module.finrank ℂ (LinearMap.range (C x)) := by
    rw [hx]
    exact Nat.le_findGreatest (P := p) (Submodule.finrank_le _) ⟨a,rfl⟩
  refine ⟨x, LinearMap.ker_eq_bot.mp ?_⟩
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  exact used y <|
    maximal_slice_kernel_is_global C C' gram x hx' y (LinearMap.mem_ker.mp hy)

/-- The cited compressed local-rank inequality, directly from the
crossed Gram identity. Applies to every first compression and every
second-direction subspace disjoint from its unused directions. -/
theorem compressed_local_rank_bound_from_crossgram
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (C' : A → B → E')
    (gram : CrossGram (fun x y => C x y) C') : CompressedLocalRankBound C := by
  intro U Z hdisj
  let D : U →ₗ[ℂ] Z →ₗ[ℂ] E :=
    (LinearMap.domRestrict' Z).comp (C.comp U.subtype)
  have gram' : CrossGram (fun (x : U) (y : Z) => D x y) (fun x y => C' x.1 y.1) :=
    fun x z y w => gram x.1 z.1 y.1 w.1
  have used (y : Z) (hy : ∀ a, D a y = 0) : y = 0 := by
    apply Subtype.ext
    have hj : y.1 ∈ zeroFiber C U := mem_zeroFiber.mpr fun a ha => hy ⟨a,ha⟩
    exact Submodule.disjoint_def.mp hdisj y.1 y.2 hj
  obtain ⟨u,hu⟩ := exists_injective_ppt_slice D (fun x y => C' x.1 y.1) gram' used
  have sub : LinearMap.range (D u) ≤ gramSpan C U Z := by
    rintro z ⟨w,rfl⟩
    exact Submodule.subset_span ⟨u.1,u.2,w.1,w.2,rfl⟩
  exact (LinearEquiv.ofInjective (D u) hu).finrank_eq.le.trans (Submodule.finrank_mono sub)

/-- Rank-bound Lemma 1 with no separate local-rank inequality premise. -/
theorem surplus_mono_of_crossgram
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (C' : A → B → E')
    (gram : CrossGram (fun x y => C x y) C')
    {U U' : Submodule ℂ A} (hU : U' ≤ U) : surplus C U' ≤ surplus C U :=
  surplus_mono gram (compressed_local_rank_bound_from_crossgram C C' gram) hU

#print axioms maximal_slice_kernel_is_global
#print axioms exists_injective_ppt_slice
#print axioms compressed_local_rank_bound_from_crossgram
#print axioms surplus_mono_of_crossgram
end PPTRank

