import Suite.RankV10ActualTwoCoreFixedSaturatedShift
import Suite.RankV10ActualGoodSlicePolynomialGuards
import Suite.RankV10ActualNormalizedExternalNegativeGeometry
import Suite.RankV10ActualOldInnerSecondShrink
import Suite.RankV10ActualInnerExternalBothProjections

namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
set_option maxHeartbeats 3600000

/-- The exact inner comparison and fixed global shift with genuine
normalized group witnesses: polynomial guards, projection membership and
negative directions are proved from the original Gram maps. -/
theorem actual_normalized_two_core_has_fixed_shift
    {A B E E' σ ν m ι : Type 0}
    [Fintype σ] [Fintype ν] [Fintype m] [Fintype ι]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=>C a b) (fun a b=>Cp a b))
    (U H : Submodule ℂ A) (comp : IsCompl U H)
    (htwo : ∀ b : B,b≠0→2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (e : Basis σ ℂ H) (bv : Basis ν ℂ (zeroFiber C U)) (be : Basis m ℂ E)
    (Q : Submodule ℂ B)
    (dimIn : Module.finrank ℂ (LinearMap.range ((LinearMap.domRestrict' Q).comp (C.comp U.subtype)))=2)
    (rankIn : Module.finrank ℂ (gramSpan C U Q)=Module.finrank ℂ Q+1)
    (fullIn : ∀ q : Q,(∀ u : U,C u q=0)→q=0)
    (d : ℕ) (dimE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (sat : Fintype.card ι+surplus C U=d)
    (noRows : NoMatchedProductRow (fun a b=>C a b) (fun a b=>Cp a b))
    (l : ι → U →ₗ[ℂ] ℂ)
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
    (hT : Q ≤ ⨅ i, LinearMap.ker (P i))
    (hQ : (⨅ i, LinearMap.ker (P i)) ≤ Q ⊔ zeroFiber C U) :
    ∃ shift : Q→ₗ[ℂ] zeroFiber C U,
      Function.Injective (Q.subtype-(zeroFiber C U).subtype.comp shift) ∧
      ∀ (a : A) (q : Q), C a ((q:B)-(shift q:B))∈gramSpan C U Q ∧ Cp a ((q:B)-(shift q:B))∈actualOldInnerPrimedSpan Cp U Q := by
  classical
  have fullB : ∀ b, (∀ a, C a b=0) → b=0 := by
    intro b hb
    by_contra hn
    have hz : C.flip b=0 := by ext a; exact hb a
    have H := htwo b hn
    rw [hz,LinearMap.range_zero,finrank_bot] at H
    omega
  obtain ⟨M,Mhit,Mscalar,Mgeom⟩ :=
    actual_normalized_external_groups_have_negative_witness_geometry C Cp g noRows U l
      n K emb P hP crossP J Jp old oldp u₀ hu₀ gen cover sep
  obtain ⟨h,hI,hN⟩ := exists_good_in_first_complement_for_external_classes C
    (fun a b=>Cp a b) g fullB U H comp n M l Mscalar Mhit
  let Ch : H →ₗ[ℂ] zeroFiber C U →ₗ[ℂ] E :=
    (LinearMap.domRestrict' (zeroFiber C U)).comp (C.comp H.subtype)
  obtain ⟨f,y,hy,line,good⟩ := actual_good_slice_polynomial_guards e Ch n
    (fun i=>(M i).comp H.subtype) h hI hN
  have groupProj := (actual_normalized_groups_split_and_restrict_both_projections C Cp g U l
    n K emb P hP crossP J Jp old oldp u₀ hu₀ gen cover sep).2.2.2.2
  obtain ⟨R,Rp⟩ := actual_old_inner_spans_ignore_unused_second_summand C Cp g U
    (⨅ i, LinearMap.ker (P i)) Q hT hQ
  refine actual_two_core_has_fixed_inner_shift_from_true_saturation C Cp g U H comp htwo
    e bv be Q dimIn rankIn fullIn d dimE sat f Finset.univ y (fun i _=>hy i) line
    (fun z hz=>(good z (fun i=>hz i (Finset.mem_univ i))).1) ?_ ?_
  · intro a q
    have hh := groupProj a q (hT q.property)
    rw [R] at hh
    rw [← actualOldInnerPrimedSpan_eq_groupSpan,Rp] at hh
    exact hh
  · intro z hz
    obtain ⟨w,hn,hpair,hinner⟩ := Mgeom (e.equivFun.symm z)
      (good z (fun i=>hz i (Finset.mem_univ i))).2
    refine ⟨w,hn,hpair,fun q i=>hinner q ?_ i⟩
    intro j
    exact LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp (hT q.property)) j)
  
#print axioms actual_normalized_two_core_has_fixed_shift
end PPTRank
