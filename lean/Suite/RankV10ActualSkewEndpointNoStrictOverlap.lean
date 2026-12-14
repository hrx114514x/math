import Suite.RankV10ActualSkewConnectorCross
import Suite.RankV10ActualSkewCommonNeighborDiagonalOrthogonality
import Suite.RankV10ActualOrthogonalPairWedgeTrace
import Suite.RankV10OrthogonalEndpointGroupBudgetsForceSharedAxis
import Suite.RankV10EndpointIncidenceSpans
namespace PPTRank
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 5000000
/-- Terminal actual no-skew contradiction from the original endpoint
projection alternatives. Every trace budget, diagonal orthogonality,
positive group weight, and common Gram axis is furnished internally. -/
theorem actual_skew_endpoint_geometry_cannot_have_strict_gram_overlap
    {E J K : Type*} [Fintype J] [Fintype K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J → Submodule ℂ E) (U V : Submodule ℂ E)
    (hu : 0<Module.finrank ℂ U) (hv : 1<Module.finrank ℂ V)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2)=(Module.finrank ℂ E).choose 2)
    (f : K ↪ J) (p q : K → ℂ) (hPairs : Function.Injective (fun k => (q k,p k))) (a b : K → E)
    (ha : ∀ k,a k∈L (f k)) (hb : ∀ k,b k∈L (f k))
    (hA : ∀ k,⟪a k,a k⟫_ℂ=1) (hB : ∀ k,⟪b k,b k⟫_ℂ=1)
    (hIndA : ∀ k,a k-⟪b k,a k⟫_ℂ • b k≠0)
    (hIndB : ∀ k,b k-⟪a k,b k⟫_ℂ • a k≠0)
    (hU : ∀ k, projectedGramSubspace (L (f k)) U≤Submodule.span ℂ ({a k}:Set E))
    (hV : ∀ k, projectedGramSubspace (L (f k)) V≤Submodule.span ℂ ({b k}:Set E))
    (hOther : ∀ j, j∉Set.range f → ∀ x∈U, ∀ y∈V,
      (L j).orthogonalProjection x=0 ∨ (L j).orthogonalProjection y=0)
    (hUV : ∀ x∈U, ∀ y∈V, ⟪x,y⟫_ℂ=0)
    (hNonzero : ∀ k, ∃ x∈U, ∃ y∈V, (L (f k)).orthogonalProjection x≠0 ∧
      (L (f k)).orthogonalProjection y≠0)
    (hGeometry : ∀ k l, k≠l →
      (L (f l) ≤ (L (f k))ᗮ) ∨
      (p k=p l ∧ projectedGramSubspace (L (f k)) (L (f l))≤Submodule.span ℂ ({b k}:Set E)) ∨
      (q k=q l ∧ projectedGramSubspace (L (f l)) (L (f k))≤Submodule.span ℂ ({a l}:Set E)))
    (hStrict : ∀ i j, i≠j → ‖(L j).orthogonalProjection.comp (L i).subtypeL‖<1) : False := by
  classical
  let aH (k : K) := a k-⟪b k,a k⟫_ℂ • b k
  let bH (k : K) := b k-⟪a k,b k⟫_ℂ • a k
  have haH (k) : aH k∈L (f k) := (L (f k)).sub_mem (ha k) ((L (f k)).smul_mem _ (hb k))
  have hbH (k) : bH k∈L (f k) := (L (f k)).sub_mem (hb k) ((L (f k)).smul_mem _ (ha k))
  have hAb (k) : ⟪aH k,b k⟫_ℂ=0 := by
    have H : ⟪b k,aH k⟫_ℂ=0 := by simp [aH,inner_sub_right,inner_smul_right,hB]
    rw [←inner_conj_symm,H,map_zero]
  have hBa (k) : ⟪bH k,a k⟫_ℂ=0 := by
    have H : ⟪a k,bH k⟫_ℂ=0 := by simp [bH,inner_sub_right,inner_smul_right,hA]
    rw [←inner_conj_symm,H,map_zero]
  have hO := actual_skew_connector_cross_orthogonality (L ∘ f) p q a b aH bH haH hbH hAb hBa hGeometry
  have hDiag := actual_skew_common_neighbor_diagonal_orthogonality L U V hCross hCount f a b ha hb
    hA hB hIndA hIndB hU hV hOther
      (fun y hy x hx => by rw [←inner_conj_symm,hUV x hx y hy,map_zero])
      (fun k l h => by rw [←inner_conj_symm,hO l k (Ne.symm h),map_zero]) hNonzero
  have hUA (k : K) : ‖a k‖=1 := by
    have H := hA k
    rw [inner_self_eq_norm_sq_to_K] at H
    have HH : ‖a k‖^2=1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow,Complex.ofReal_one]
      exact H
    nlinarith [norm_nonneg (a k)]
  have hUB (k : K) : ‖b k‖=1 := by
    have H := hB k
    rw [inner_self_eq_norm_sq_to_K] at H
    have HH : ‖b k‖^2=1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow,Complex.ofReal_one]
      exact H
    nlinarith [norm_nonneg (b k)]
  have hTrace := actual_orthogonal_pair_wedge_trace_in_common_neighbor_axes L U V hCross hCount
    f a b ha hb hUA hUB hDiag
    (fun k x hx => hU k ⟨x,hx,rfl⟩) (fun k y hy => hV k ⟨y,hy,rfl⟩) hOther hUV
  have hK : Nonempty K := by
    by_cases H : Nonempty K
    · exact H
    exfalso
    letI : IsEmpty K := not_nonempty_iff.mp H
    have H' : (0:ℝ)<(Module.finrank ℂ U:ℝ)*(Module.finrank ℂ V:ℝ) :=
      mul_pos (by exact_mod_cast hu) (by exact_mod_cast (Nat.zero_lt_one.trans hv))
    exact (ne_of_gt H') (by simpa using hTrace)
  let Q := Set.range q
  let P := Set.range p
  let q' (k : K) : Q := ⟨q k,Set.mem_range_self k⟩
  let p' (k : K) : P := ⟨p k,Set.mem_range_self k⟩
  letI : Fintype Q := (Set.finite_range q).fintype
  letI : Fintype P := (Set.finite_range p).fintype
  obtain ⟨k₀⟩ := hK
  letI : Nonempty Q := ⟨q' k₀⟩
  have hqp : Function.Injective (fun k => (q' k,p' k)) := by
    intro i j H
    apply hPairs
    exact congrArg (fun x : Q×P => (x.1.1,x.2.1)) H
  have hq : Function.Surjective q' := by rintro ⟨x,⟨k,hk⟩⟩; exact ⟨k,Subtype.ext hk⟩
  have hp : Function.Surjective p' := by rintro ⟨x,⟨k,hk⟩⟩; exact ⟨k,Subtype.ext hk⟩
  let A (g : Q) := Submodule.span ℂ (a '' {k | q' k=g})
  let B (g : P) := Submodule.span ℂ (b '' {k | p' k=g})
  let a' (k) : A (q' k) := ⟨a k,Submodule.subset_span ⟨k,rfl,rfl⟩⟩
  let b' (k) : B (p' k) := ⟨b k,Submodule.subset_span ⟨k,rfl,rfl⟩⟩
  have hGroups := actual_skew_connector_distinct_endpoint_groups_orthogonal (L ∘ f) p q a b ha hb hDiag hGeometry
  have hA' : ∀ i j, i≠j → ∀ x∈A i, ∀ y∈A j, ⟪x,y⟫_ℂ=0 :=
    endpoint_incidence_spans_are_orthogonal a q' (fun i j h => hGroups.1 i j (fun H => h (Subtype.ext H)))
  have hB' : ∀ i j, i≠j → ∀ x∈B i, ∀ y∈B j, ⟪x,y⟫_ℂ=0 :=
    endpoint_incidence_spans_are_orthogonal b p' (fun i j h => hGroups.2 i j (fun H => h (Subtype.ext H)))
  have hPa (k : K) : U.orthogonalProjection (a k:E)≠0 := by
    obtain ⟨x,hx,_,_,hxk,_⟩ := hNonzero k
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hU k ⟨x,hx,rfl⟩)
    change c • a k=((L (f k)).orthogonalProjection x:E) at hc
    have hc0 : c≠0 := fun H => hxk (Subtype.ext (by simpa [H] using hc.symm))
    exact reverse_projection_nonzero_of_actual_normal_incidence U (L (f k)) _ (ha k) (hA k)
      ⟨x,hx,c,hc0,hc.symm⟩
  have hPb (k : K) : V.orthogonalProjection (b k:E)≠0 := by
    obtain ⟨_,_,y,hy,_,hyk⟩ := hNonzero k
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hV k ⟨y,hy,rfl⟩)
    change c • b k=((L (f k)).orthogonalProjection y:E) at hc
    have hc0 : c≠0 := fun H => hyk (Subtype.ext (by simpa [H] using hc.symm))
    exact reverse_projection_nonzero_of_actual_normal_incidence V (L (f k)) _ (hb k) (hB k)
      ⟨y,hy,c,hc0,hc.symm⟩
  obtain ⟨k,l,hkl,w,hwk,hwl,hw0⟩ :=
    actual_orthogonal_endpoint_group_budgets_force_shared_axis (L ∘ f) U V
      hu hv q' p' hq hp hqp A B hA' hB' a' b' ha hUA hUB hPa hPb hTrace.symm
  letI : Nontrivial (L (f k)) :=
    Submodule.nontrivial_iff_ne_bot.mpr (fun H => hw0 (by simpa [H] using hwk))
  have H := (gram_cross_projection_norm_one_iff_nonzero_common_axis (L (f k)) (L (f l))).mpr
    ⟨w,hwk,hwl,hw0⟩
  exact (ne_of_lt (hStrict (f k) (f l) (fun H => hkl (f.injective H)))) H
#print axioms actual_skew_endpoint_geometry_cannot_have_strict_gram_overlap
end PPTRank
