import Suite.RankV10GeneralSegreHopfDescent
open MvPolynomial
open scoped BigOperators
namespace PPTRank

/-- A one-dimensional first compression has exactly its actual local
second rank, so its surplus is zero without any span hypothesis. -/
theorem one_first_direction_actual_surplus_zero
    {A B E : Type}
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (a : A) :
    surplus C₀ (Submodule.span ℂ {a}) = 0 := by
  let U := Submodule.span ℂ ({a} : Set A)
  have hK : zeroFiber C₀ U = LinearMap.ker (C₀ a) := by
    ext b
    constructor
    · intro hb
      exact mem_zeroFiber.mp hb a (Submodule.subset_span (by simp))
    · intro hb
      apply mem_zeroFiber.mpr
      intro x hx
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hb0 : C₀ a b=0 := hb
      rw [map_smul C₀,LinearMap.smul_apply,hb0,smul_zero]
  have hG : gramSpan C₀ U ⊤ = LinearMap.range (C₀ a) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,b,_,rfl⟩
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
      refine ⟨t • b,?_⟩
      rw [map_smul,map_smul C₀,LinearMap.smul_apply]
    · rintro _ ⟨b,rfl⟩
      exact Submodule.subset_span ⟨a,Submodule.subset_span (by simp),b,Submodule.mem_top,rfl⟩
  change surplus C₀ U=0
  unfold surplus localRankB
  rw [hK,hG]
  have h := (C₀ a).finrank_range_add_finrank_ker
  omega

/-- Both geometric alternatives of the manuscript's single-core
descent now hold: line restriction for t≤e+2 and a true maximal
zero-fiber for t≥e+3. Rank-one slices are excluded as in the source. -/
theorem actual_single_core_geometric_compression_step
    {A B E E' : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C₀ : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C₀ a b) Cp) (d : ℕ)
    (hD : 0 < d) (hE : Module.finrank ℂ E=Module.finrank ℂ B+d)
    (hA : 2 ≤ Module.finrank ℂ A) (hB : 0 < Module.finrank ℂ B)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C₀.flip b))) :
    ∃ U : Submodule ℂ A,
      CompressionStep (Module.finrank ℂ A) d (Module.finrank ℂ U) (surplus C₀ U) := by
  by_cases hSmall : Module.finrank ℂ A ≤ d+2
  · obtain ⟨a,ha⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank ℂ A by omega)
    refine ⟨Submodule.span ℂ {a},?_⟩
    have hs : surplus C₀ (Submodule.span ℂ ({a} : Set A))=0 :=
      @one_first_direction_actual_surplus_zero A B E _ _ _ _ _ _ _ _ C₀ a
    rw [hs,finrank_span_singleton ha]
    unfold CompressionStep
    omega
  · have hBig : d+3 ≤ Module.finrank ℂ A := by omega
    obtain ⟨_,U,_,_,_,_,_,_,h⟩ :=
      large_crossed_gram_core_actual_maximal_zero_fiber_step (A:=A) (B:=B) (E:=E) (E':=E') C₀ Cp g d hE hBig hB htwo
    exact ⟨U,h⟩

#print axioms one_first_direction_actual_surplus_zero
#print axioms actual_single_core_geometric_compression_step

end PPTRank
