import Suite.RankV10ActualSkewEndpointNoStrictOverlap
import Suite.RankV10ActualSkewEndpointProjectionAlternatives
import Suite.RankV10ActualGramNeighborSymmetry
import Suite.RankV10ActualNormalUnitAxis
namespace PPTRank
open scoped InnerProductSpace BigOperators Classical
set_option maxHeartbeats 5300000
/-- Concurrency of the source's actual local correction lines.
Assuming literal projective normal-line incidence, strict Gram overlap
and the literal mixed neighbor meetings, all skew pairs are ruled out;
three independent old directions then force one common correction. -/
theorem actual_old_gram_correction_lines_concurrent
    {A E J : Type*} [AddCommGroup A] [Module ℂ A] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J → Submodule ℂ E) (o d : J → A)
    (hD : ∀ i j, i≠j → LinearIndependent ℂ (![d i,d j] : Fin 2 → A))
    (hDim : ∀ i, 1<Module.finrank ℂ (L i))
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2)=(Module.finrank ℂ E).choose 2)
    (hLaw : ∀ k l m, actualGramNeighbor L k l → actualGramNeighbor L k m →
      (projectedGramSubspace (L k) (L l)=projectedGramSubspace (L k) (L m) ↔
      d m∈Submodule.span ℂ ({d k,d l}:Set A)))
    (hMeet : ∀ i j, actualGramNeighbor L i j →
      ∃ p, p∈affineLine (K:=ℂ) (o i) (d i) ∧ p∈affineLine (K:=ℂ) (o j) (d j))
    (hStrict : ∀ i j, i≠j → ‖(L j).orthogonalProjection.comp (L i).subtypeL‖<1)
    (i₀ j₀ k₀ : J) (hThree : LinearIndependent ℂ (![d i₀,d j₀,d k₀] : Fin 3 → A)) :
    ∃ p, ∀ l, p∈affineLine (K:=ℂ) (o l) (d l) := by
  classical
  apply concurrent_of_pairwise_and_three_independent o d i₀ j₀ k₀ hThree
  intro i j
  by_cases hij : i=j
  · subst j
    exact ⟨o i,⟨0,by simp⟩,⟨0,by simp⟩⟩
  by_cases hNo : ∃ p, p∈affineLine (K:=ℂ) (o i) (d i) ∧ p∈affineLine (K:=ℂ) (o j) (d j)
  · exact hNo
  exfalso
  have hSkew (p q : ℂ) : o i+p • d i≠o j+q • d j :=
    fun h => hNo ⟨_,⟨p,rfl⟩,⟨q,h⟩⟩
  have hFrame := skew_old_lines_give_independent_endpoint_frame (o i) (o j) (d i) (d j) (hD i j hij) hSkew
  have hNij : ¬actualGramNeighbor L i j := fun h => hNo (hMeet i j h)
  have hOrth := actual_gram_non_neighbor_is_orthogonal L i j hij hNij
  let K := {k : J // actualGramNeighbor L i k ∧ actualGramNeighbor L j k}
  let f : K ↪ J := ⟨Subtype.val,Subtype.val_injective⟩
  have hIK (k : K) : actualGramNeighbor L i (f k) := k.2.1
  have hJK (k : K) : actualGramNeighbor L j (f k) := k.2.2
  choose p q c hc hC hConnector using fun k : K =>
    affine_line_through_skew_endpoints_is_actual_connector (o i) (o j) (d i) (d j)
      (o (f k)) (d (f k)) hSkew (hMeet i (f k) (hIK k)) (hMeet j (f k) (hJK k))
  have hCAbs : Function.Injective (fun k => (q k,p k)) :=
    skew_connector_endpoint_pair_injective (o i) (o j) (d i) (d j) p q c (d ∘ f) hc hC
      (fun a b h => hD _ _ (fun H => h (f.injective H)))
  choose a ha hA hProjA hNonzeroA using fun k : K =>
    actual_cross_rank_one_nonorthogonal_range_has_unit_axis (L i) (L (f k)) (hCross i _ (hIK k).1)
      ((actual_gram_inner_incidence_iff_nonzero_cross_projection _ _).mp (hIK k).2)
  choose b hb hB hProjB hNonzeroB using fun k : K =>
    actual_cross_rank_one_nonorthogonal_range_has_unit_axis (L j) (L (f k)) (hCross j _ (hJK k).1)
      ((actual_gram_inner_incidence_iff_nonzero_cross_projection _ _).mp (hJK k).2)
  have hProjNe (k : K) : projectedGramSubspace (L (f k)) (L i)≠projectedGramSubspace (L (f k)) (L j) := by
    intro H
    have h := (hLaw (f k) i j (actual_gram_neighbor_is_symmetric L (hIK k))
      (actual_gram_neighbor_is_symmetric L (hJK k))).mp H
    have h' : d j∈Submodule.span ℂ ({d i,d (f k)}:Set A) := by rwa [Set.pair_comm]
    have G := projective_span_exchange_of_independent_old_directions (d i) (d j) (d (f k)) (hD i j hij) h'
    have D := (skew_connector_directions_and_endpoint_collinearity (o i) (o j) (d i) (d j)
      hFrame (p k) (q k) (p k) (q k)).1
    apply D
    rw [hC k]
    exact Submodule.smul_mem _ _ G
  have hIndA (k : K) : a k-⟪b k,a k⟫_ℂ • b k≠0 := by
    intro H
    have ha0 : a k≠0 := fun h => by simpa [h] using hA k
    have hb0 : b k≠0 := fun h => by simpa [h] using hB k
    have H' := sub_eq_zero.mp H
    have hLe : Submodule.span ℂ ({a k}:Set E)≤Submodule.span ℂ ({b k}:Set E) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_span_singleton.mpr ⟨_,H'.symm⟩)
    have hEq := Submodule.eq_of_le_of_finrank_eq hLe
      ((finrank_span_singleton (K:=ℂ) ha0).trans (finrank_span_singleton (K:=ℂ) hb0).symm)
    exact hProjNe k ((hProjA k).trans (hEq.trans (hProjB k).symm))
  have hIndB (k : K) : b k-⟪a k,b k⟫_ℂ • a k≠0 := by
    intro H
    have ha0 : a k≠0 := fun h => by simpa [h] using hA k
    have hb0 : b k≠0 := fun h => by simpa [h] using hB k
    have H' := sub_eq_zero.mp H
    have hLe : Submodule.span ℂ ({b k}:Set E)≤Submodule.span ℂ ({a k}:Set E) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_span_singleton.mpr ⟨_,H'.symm⟩)
    have hEq := Submodule.eq_of_le_of_finrank_eq hLe
      ((finrank_span_singleton (K:=ℂ) hb0).trans (finrank_span_singleton (K:=ℂ) ha0).symm)
    exact hProjNe k ((hProjA k).trans (hEq.symm.trans (hProjB k).symm))
  have hGeo := actual_skew_endpoint_projection_alternatives_for_nonorthogonal_pairs L o d i j hFrame f p q c hc hC hConnector a b
    hProjA hProjB
    (fun k l hk horth _ => by
      have h : actualGramNeighbor L (f k) (f l) := Classical.byContradiction
        (fun h => horth (actual_gram_non_neighbor_is_orthogonal L _ _ (fun H => hk (f.injective H)) h))
      refine ⟨?_,?_⟩
      · intro H
        apply Eq.symm
        apply (hLaw (f k) j (f l) (actual_gram_neighbor_is_symmetric L (hJK k)) h).mpr
        rwa [Set.pair_comm]
      · intro H
        apply Eq.symm
        apply (hLaw (f l) i (f k) (actual_gram_neighbor_is_symmetric L (hIK l))
          (actual_gram_neighbor_is_symmetric L h)).mpr
        rwa [Set.pair_comm])
    (fun k l hk => by
      by_cases h : actualGramNeighbor L (f k) (f l)
      · exact Or.inr (hMeet _ _ h)
      · exact Or.inl (actual_gram_non_neighbor_is_orthogonal L _ _ (fun H => hk (f.injective H)) h))
  have hOther (r : J) (hr : r∉Set.range f) (x : E) (hx : x∈L i) (y : E) (hy : y∈L j) :
      (L r).orthogonalProjection x=0 ∨ (L r).orthogonalProjection y=0 := by
    by_cases hi : i=r
    · subst r
      exact Or.inr (Submodule.orthogonalProjection_eq_zero_iff.mpr (hOrth hy))
    by_cases hj : j=r
    · subst r
      exact Or.inl (actual_gram_orthogonal_input_zero_projection _ _ hOrth x hx)
    by_cases h₁ : actualGramNeighbor L i r
    · have h₂ : ¬actualGramNeighbor L j r := fun h₂ => hr ⟨⟨r,h₁,h₂⟩,rfl⟩
      exact Or.inr (actual_gram_non_neighbor_zero_projection L j r hj h₂ y hy)
    · exact Or.inl (actual_gram_non_neighbor_zero_projection L i r hi h₁ x hx)
  exact actual_skew_endpoint_geometry_cannot_have_strict_gram_overlap L (L i) (L j)
    (Nat.zero_lt_one.trans (hDim i)) (hDim j) hCross hCount f p q hCAbs a b ha hb hA hB
    hIndA hIndB (fun k => (hProjA k).le) (fun k => (hProjB k).le) hOther
    (fun x hx y hy => (Submodule.mem_orthogonal _ _).mp (hOrth hy) x hx)
    (fun k => by
      obtain ⟨x,hx,hxn⟩ := hNonzeroA k
      obtain ⟨y,hy,hyn⟩ := hNonzeroB k
      exact ⟨x,hx,y,hy,hxn,hyn⟩) hGeo hStrict
#print axioms actual_old_gram_correction_lines_concurrent
end PPTRank
