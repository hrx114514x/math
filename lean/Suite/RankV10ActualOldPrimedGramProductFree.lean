import Suite.RankV10ActualPrimedOldExterior
import Suite.RankV10ActualStrictProjectiveMass
import Suite.RankV10ExteriorTightSupportedVectorMass
import Suite.RankV10PrimedRangeProductFunctional
namespace PPTRank
open scoped Matrix BigOperators InnerProductSpace Classical
set_option maxHeartbeats 5000000
/-- The product-free old core remains product-free after partial
transpose. A primed product forces maximal mass on its first-factor
kernel line; the literal unprimed pencil forbids that saturation. -/
theorem actual_old_primed_gram_product_free_from_strict_projectors
    {A B E E' J : Type*} [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (hA : Module.finrank ℂ A=3) (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (hEp : Module.finrank ℂ E'=Module.finrank ℂ B+1)
    (hn : 0<Module.finrank ℂ B)
    (htwo : ∀ b : B,b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (x : J→A) (hx : ∀ i,x i≠0) (hx' : ∀ i j, i≠j → x j∉Submodule.span ℂ {x i})
    (hProjective : ∀ i j (a b : ℂ), a≠0 → b≠0 → a • x i=b • x j → i=j)
    (hAll : ∀ a,a≠0 → ¬Function.Injective (C a) → ∃ j,a∈Submodule.span ℂ {x j})
    (hK : ∀ j,LinearMap.ker (C (x j))≠⊥)
    (hSmall : ∀ j,Module.finrank ℂ (LinearMap.ker (C (x j)))<Module.finrank ℂ B)
    (count : (∑ j,(Module.finrank ℂ (LinearMap.ker (C (x j)))+1).choose 2)=
      (Module.finrank ℂ B+1).choose 2)
    (hStrict : let L (j : J) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
      ∀ i j, i≠j → ‖(L j).orthogonalProjection.comp (L i).subtypeL‖<1)
    (d : Basis (Fin 3) ℂ A) (e : Basis (Fin (Module.finrank ℂ B)) ℂ B) :
    ∀ a : Fin 3→ℂ, ∀ b : Fin (Module.finrank ℂ B)→ℂ,
      let v : Fin 3 × Fin (Module.finrank ℂ B)→ℂ := fun p => a p.1*b p.2
      v≠0 → v∉LinearMap.range
        (actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ B) => Cp (d p.1) (e p.2))).mulVecLin := by
  classical
  intro a b
  dsimp only
  intro h0 hR
  obtain ⟨u,l,r,hu,hl,hr,row⟩ := primed_actual_gram_range_product_gives_product_functional Cp d e a b h0 hR
  let P := LinearMap.ker l
  have hrank : Module.finrank ℂ (LinearMap.range l)=1 := by
    have hrt : LinearMap.range l=⊤ := by
      rw [LinearMap.range_eq_top]
      have h : ∃ a, l a≠0 := by
        apply Classical.byContradiction
        intro h
        exact hl (LinearMap.ext fun a => Classical.byContradiction fun hh => h ⟨a,hh⟩)
      obtain ⟨a,ha⟩ := h
      intro t
      exact ⟨(t/(l a)) • a,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ha]⟩
    rw [hrt,finrank_top]
    exact Module.finrank_self ℂ
  have hP : Module.finrank ℂ P=2 := by
    have H := LinearMap.finrank_range_add_finrank_ker l
    rw [hrank,hA] at H
    change 1+Module.finrank ℂ P=3 at H
    omega
  let Lp (j : J) := Submodule.span ℂ {z | ∃ a b, b∈LinearMap.ker (C (x j)) ∧ z=Cp a b}
  let k (j : J) := Module.finrank ℂ (LinearMap.ker (C (x j)))
  obtain ⟨hNormalp,hCover,hDim,hCross,hCount⟩ :=
    actual_primed_old_normals_equal_normal_cover_and_exterior C Cp g hA d hn hEp htwo x hx hx' hK count
  have hProj (j : J) (hj : x j∉P) : (Lp j).orthogonalProjection u=0 := by
    apply Submodule.orthogonalProjection_eq_zero_iff.mpr
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro z hz
    refine Submodule.span_induction (p := fun z _ => ⟪u,z⟫_ℂ=0) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a,b,hb,rfl⟩
      have zero : Cp (x j) b=0 := (paired_zeros g (x j) b).mp hb
      have H := row (x j) b
      rw [zero,inner_zero_right] at H
      have hh : star (l (x j))≠0 := star_ne_zero.mpr hj
      have r0 := (mul_eq_zero.mp H.symm).resolve_left hh
      rw [row,r0,mul_zero]
    · simp
    · intro v w _ _ hv hw; simp [inner_add_right,hv,hw]
    · intro c v _ hv; simp [inner_smul_right,hv]
  have H := actual_strict_cross_norm_old_line_mass_lt_n C (fun a b => Cp a b) g hA hE hn htwo x hx
      hProjective hAll hK hSmall hStrict P hP
  have eq := exterior_tight_supported_vector_saturates_mass Lp k _ hEp hDim hCross hCount
    (fun j => x j∈P) u hu hProj H.le
  exact (ne_of_lt H) eq
#print axioms actual_old_primed_gram_product_free_from_strict_projectors
end PPTRank
