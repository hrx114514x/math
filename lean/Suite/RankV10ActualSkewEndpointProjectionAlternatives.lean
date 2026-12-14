import Suite.RankV10AffineLineActualConnector
import Suite.RankV10ActualNormalUnitAxis
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2700000
/-- Scaling distinct nonzero projective representatives leaves the
membership of a projective two-vector span unchanged. -/
theorem actual_connector_collinearity_transfers_to_old_labels
    {A : Type*} [AddCommGroup A] [Module ℂ A] (u x y d e : A)
    (s t : ℂ) (ht : t≠0) (hd : d=s • x) (he : e=t • y)
    (h : e∈Submodule.span ℂ ({u,d}:Set A)) :
    y∈Submodule.span ℂ ({u,x}:Set A) := by
  let S := Submodule.span ℂ ({u,x}:Set A)
  have hLe : Submodule.span ℂ ({u,d}:Set A)≤S := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact Submodule.subset_span (by simp)
    · obtain rfl := Set.mem_singleton_iff.mp hz
      rw [hd]
      exact S.smul_mem _ (Submodule.subset_span (by simp))
  have hz := hLe h
  rw [he] at hz
  exact (Submodule.smul_mem_iff _ ht).mp hz

/-- Exact endpoint projection alternatives from affine geometry and the
normal-line projective incidence law. -/
theorem actual_skew_endpoint_projection_alternatives_for_nonorthogonal_pairs
    {A E J K : Type*} [AddCommGroup A] [Module ℂ A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J → Submodule ℂ E) (o d : J → A)
    (i j : J) (hFrame : LinearIndependent ℂ (![d i,d j,o j-o i] : Fin 3 → A))
    (f : K ↪ J) (p q c : K → ℂ) (hc : ∀ k,c k≠0)
    (hD : ∀ k, (o j+q k • d j)-(o i+p k • d i)=c k • d (f k))
    (hConnector : ∀ k z, z∈affineLine (K:=ℂ) (o (f k)) (d (f k)) →
      ∃ s : ℂ, z=(o i+p k • d i)+s • ((o j+q k • d j)-(o i+p k • d i)))
    (a b : K → E)
    (hProjI : ∀ k, projectedGramSubspace (L (f k)) (L i)=Submodule.span ℂ ({a k}:Set E))
    (hProjJ : ∀ k, projectedGramSubspace (L (f k)) (L j)=Submodule.span ℂ ({b k}:Set E))
    (hCollinearity : ∀ k l, k≠l → ¬L (f l) ≤ (L (f k))ᗮ → (∃ p, p∈affineLine (K:=ℂ) (o (f k)) (d (f k)) ∧
        p∈affineLine (K:=ℂ) (o (f l)) (d (f l))) →
        (d (f l)∈Submodule.span ℂ ({d j,d (f k)}:Set A) →
          projectedGramSubspace (L (f k)) (L (f l))=projectedGramSubspace (L (f k)) (L j)) ∧
        (d (f k)∈Submodule.span ℂ ({d i,d (f l)}:Set A) →
          projectedGramSubspace (L (f l)) (L (f k))=projectedGramSubspace (L (f l)) (L i)))
    (hMeet : ∀ k l, k≠l → (L (f l) ≤ (L (f k))ᗮ) ∨
      ∃ z, z∈affineLine (K:=ℂ) (o (f k)) (d (f k)) ∧ z∈affineLine (K:=ℂ) (o (f l)) (d (f l))) :
    ∀ k l, k≠l →
      (L (f l) ≤ (L (f k))ᗮ) ∨
      (p k=p l ∧ projectedGramSubspace (L (f k)) (L (f l))≤Submodule.span ℂ ({b k}:Set E)) ∨
      (q k=q l ∧ projectedGramSubspace (L (f l)) (L (f k))≤Submodule.span ℂ ({a l}:Set E)) := by
  intro k l hkl
  by_cases horth : L (f l)≤(L (f k))ᗮ
  · exact Or.inl horth
  rcases hMeet k l hkl with hn|⟨z,hz₁,hz₂⟩
  · exact Or.inl hn
  right
  obtain ⟨s,hs⟩ := hConnector k z hz₁
  obtain ⟨t,ht⟩ := hConnector l z hz₂
  have hM := skew_connector_lines_intersect_only_at_shared_endpoint (o i) (o j) (d i) (d j)
    hFrame (p k) (q k) (p l) (q l) s t (hs.symm.trans ht)
  have h := hCollinearity k l hkl horth ⟨z,hz₁,hz₂⟩
  rcases hM with hp|hq
  · left
    refine ⟨hp,?_⟩
    have H := (skew_connector_directions_and_endpoint_collinearity (o i) (o j) (d i) (d j)
      hFrame (p k) (q k) (p l) (q l)).2.1 hp
    have G := actual_connector_collinearity_transfers_to_old_labels (d j) (d (f k)) (d (f l))
      _ _ (c k) (c l) (hc l) (hD k) (hD l) H
    exact (h.1 G).le.trans (hProjJ k).le
  · right
    refine ⟨hq,?_⟩
    have H := (skew_connector_directions_and_endpoint_collinearity (o i) (o j) (d i) (d j)
      hFrame (p l) (q l) (p k) (q k)).2.2 hq.symm
    have G := actual_connector_collinearity_transfers_to_old_labels (d i) (d (f l)) (d (f k))
      _ _ (c l) (c k) (hc k) (hD l) (hD k) H
    exact (h.2 G).le.trans (hProjI l).le
#print axioms actual_connector_collinearity_transfers_to_old_labels
#print axioms actual_skew_endpoint_projection_alternatives_for_nonorthogonal_pairs
end PPTRank
