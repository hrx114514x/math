import Suite.RankV10FiniteGramKernels

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 1400000

variable {A B E E' : Type*}
variable [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
variable [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- The whole affine product-zero locus, and hence its projective part, is a
finite union of linear rectangles in arbitrary finite crossed Gram dimensions.
Both factors are genuine subspaces; the second is the full common zero fiber. -/
theorem arbitrary_crossed_gram_product_zeros_finite_rectangles
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) :
    ∃ t : Finset (Submodule ℂ A), ∀ a b,
      C a b = 0 ↔ ∃ K ∈ t, a ∈ K ∧ b ∈ zeroFiber C K := by
  classical
  obtain ⟨t,ht⟩ := finite_crossed_gram_first_kernels_of_dim (Module.finrank ℂ A) C Cp g rfl
  refine ⟨t,fun a b => ⟨fun h => ?_,fun h => ?_⟩⟩
  · let K := LinearMap.ker (C.flip b)
    exact ⟨K,ht b,h,mem_zeroFiber.mpr fun c hc => hc⟩
  · obtain ⟨K,_,ha,hb⟩ := h
    exact mem_zeroFiber.mp hb a ha

/-- The actual injectivity failure set of a crossed Gram family is covered by
finitely many first subspaces of codimension at least two if all nonzero
opposite slices have rank ≥2. No rectangle enumeration is supplied. -/
theorem crossed_gram_rank_drop_finite_codim_two
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    ∃ t : Finset (Submodule ℂ A),
      (∀ K ∈ t, Module.finrank ℂ K + 2 ≤ Module.finrank ℂ A) ∧
      (∀ a, ¬ Function.Injective (C a) → ∃ K ∈ t, a ∈ K) := by
  classical
  obtain ⟨t,ht⟩ := finite_crossed_gram_first_kernels_of_dim (Module.finrank ℂ A) C Cp g rfl
  refine ⟨t.filter (fun K => Module.finrank ℂ K + 2 ≤ Module.finrank ℂ A),
    fun K hK => (Finset.mem_filter.mp hK).2,?_⟩
  intro a ha
  obtain ⟨b,hb,hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => ha (LinearMap.ker_eq_bot.mp h))
  let K := LinearMap.ker (C.flip b)
  have hd := (C.flip b).finrank_range_add_finrank_ker
  have hr := htwo b hb0
  have hk : Module.finrank ℂ K + 2 ≤ Module.finrank ℂ A := by
    dsimp only [K]
    omega
  exact ⟨K,Finset.mem_filter.mpr ⟨ht b,hk⟩,hb⟩

#print axioms arbitrary_crossed_gram_product_zeros_finite_rectangles
#print axioms crossed_gram_rank_drop_finite_codim_two
end PPTRank
