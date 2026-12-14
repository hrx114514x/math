import Suite.RankV10BirankFromDifferential
import Suite.RankV10GenericFirstSlice

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 2000000

private theorem basis_fin_three_containing_given_first
    {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (hA : Module.finrank ℂ A = 3) (x : A) (hx : x ≠ 0) :
    ∃ e : Basis (Fin 3) ℂ A, e 0 = x := by
  classical
  have hx' : LinearIndepOn ℂ id ({x} : Set A) := (linearIndepOn_singleton_iff (R := ℂ)).mpr hx
  let I := hx'.extend (Set.subset_univ _)
  let b : Basis I ℂ A := Basis.extend hx'
  let i : I := ⟨x,hx'.subset_extend (Set.subset_univ _) (Set.mem_singleton x)⟩
  letI : Finite I := b.linearIndependent.finite
  letI : Fintype I := Fintype.ofFinite I
  have hc : Fintype.card I = 3 := (Module.finrank_eq_card_basis b).symm.trans hA
  let e := Fintype.equivFinOfCardEq hc
  let f := e.trans (Equiv.swap (e i) 0)
  have he : f i = 0 := by simp [f]
  refine ⟨b.reindex f,?_⟩
  rw [Basis.reindex_apply,show f.symm 0 = i from f.injective (by simp [he])]
  exact Basis.extend_apply_self hx' i

/-- The remaining upper-birank problem is now isolated to the global
differential rank bound on the affine bilinear Gram image. This theorem
constructs the generic injective slice and its extension to a basis,
and does not assume a finite zero rectangle list. -/
theorem three_by_n_upper_birank_from_global_differential_rank
    {A B E E' : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A = 3)
    (fullA : ∀ a, (∀ b, C a b = 0) → a = 0)
    (fullE : gramSpan C ⊤ ⊤ = ⊤)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (hD : ∀ x y, Module.finrank ℂ (LinearMap.range (productBilinearDifferential C x y)) ≤
      Module.finrank ℂ B + 1) :
    Module.finrank ℂ E ≤ Module.finrank ℂ B + 1 := by
  obtain ⟨x,hx0,hx,ho⟩ := three_dimensional_generic_slice_has_single_pencil_exception C Cp g hA htwo
  obtain ⟨e,he⟩ := basis_fin_three_containing_given_first hA x hx0
  apply three_by_n_target_le_of_global_differential_bound C Cp g e fullA fullE
  · simpa only [he] using hx
  · simpa only [he] using ho
  · exact hD _

#print axioms three_by_n_upper_birank_from_global_differential_rank
end PPTRank
