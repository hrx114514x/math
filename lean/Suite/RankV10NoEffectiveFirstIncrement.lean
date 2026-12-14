import Suite.RankCompression
import Suite.RankV10PrimedAntilinear

namespace PPTRank
set_option maxHeartbeats 1500000

/-- If the old first-side space already realizes the entire effective
first support (equality of span of first slices), then every full input
has exactly the same original and primed output columns as some old
input at *all* second vectors. In particular, restricting to the old
space loses neither Gram rank. This is the first-rank-two inner branch
of the comparison after Eq. coreincrement in four-core-two.tex. -/
theorem no_effective_first_increment_preserves_both_gram_spans
    {A B F F' : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (Cp : A → B → F')
    (g : CrossGram (fun a b => C a b) Cp) (U : Submodule ℂ A)
    (dim : Module.finrank ℂ (LinearMap.range (C.domRestrict U)) =
      Module.finrank ℂ (LinearMap.range C)) :
    (∀ a, ∃ u ∈ U, ∀ b, C a b = C u b ∧ Cp a b = Cp u b) ∧
    gramSpan C U ⊤ = gramSpan C ⊤ ⊤ ∧
    Submodule.span ℂ {v | ∃ a ∈ U, ∃ b, v = Cp a b} =
      Submodule.span ℂ (Set.range (fun p : A × B => Cp p.1 p.2)) := by
  classical
  have hle : LinearMap.range (C.domRestrict U) ≤ LinearMap.range C := by
    intro y hy
    obtain ⟨u,rfl⟩ := hy
    exact ⟨u.1,rfl⟩
  have he := Submodule.eq_of_le_of_finrank_eq hle dim
  have hpair (a : A) : ∃ u ∈ U, ∀ b, C a b = C u b ∧ Cp a b = Cp u b := by
    have hm : C a ∈ LinearMap.range C := ⟨a,rfl⟩
    rw [← he] at hm
    obtain ⟨u,hu⟩ := hm
    refine ⟨u.1,u.2,fun b => ?_⟩
    have hor : C a b = C u.1 b := (DFunLike.congr_fun hu b).symm
    have hz : C (a-u.1) b = 0 := by rw [map_sub,LinearMap.sub_apply,hor,sub_self]
    have hp := (paired_zeros g (a-u.1) b).mp hz
    rw [(primed_sub_and_conj_smul_of_crossgram C Cp g).1,sub_eq_zero] at hp
    exact ⟨hor,hp⟩
  refine ⟨hpair,?_,?_⟩
  · apply le_antisymm
    · exact gramSpan_mono C le_top le_rfl
    · apply Submodule.span_le.mpr
      rintro w ⟨a,ha,b,hb,rfl⟩
      obtain ⟨u,hu,h⟩ := hpair a
      rw [(h b).1]
      exact Submodule.subset_span ⟨u,hu,b,hb,rfl⟩
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro w ⟨a,ha,b,rfl⟩
      exact Submodule.subset_span ⟨(a,b),rfl⟩
    · apply Submodule.span_le.mpr
      rintro w ⟨⟨a,b⟩,rfl⟩
      obtain ⟨u,hu,h⟩ := hpair a
      change Cp a b ∈ Submodule.span ℂ {v | ∃ a ∈ U, ∃ b, v = Cp a b}
      rw [(h b).2]
      exact Submodule.subset_span ⟨u,hu,b,rfl⟩

#print axioms no_effective_first_increment_preserves_both_gram_spans
end PPTRank
