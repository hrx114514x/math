import Suite.RankV10ThreeByNZeroComponentDimension

namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2450000

/-- The projection between actual Gram zero-fiber image spaces of
two distinct first directions of a three-by-n block has rank ≤ 1.
This is the actual linear-algebra input to exterior-square orthogonality. -/
theorem actual_nonzero_cross_projection_is_normal_to_slice
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (e : Basis (Fin 3) ℂ A)
    (hE : Module.finrank ℂ E = Module.finrank ℂ B+1)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (hBi : LinearMap.ker (C (e 0)) ≠ ⊥) (z : A)
    (hz : z ∉ Submodule.span ℂ {e 0}) :
    let Li := gramSpan C ⊤ (LinearMap.ker (C (e 0)))
    let Lj := gramSpan C ⊤ (LinearMap.ker (C z))
    let R := LinearMap.range (Li.orthogonalProjection.toLinearMap.comp Lj.subtype)
    let T : LinearMap.ker (C (e 0)) →ₗ[ℂ] Li :=
      ((C z).comp (LinearMap.ker (C (e 0))).subtype).codRestrict Li
        (fun y => Submodule.subset_span ⟨z,Submodule.mem_top,y,y.2,rfl⟩)
    R≠⊥ → R = (LinearMap.range T)ᗮ := by
  classical
  dsimp only
  let x := e 0
  let Ki := LinearMap.ker (C x)
  let Kj := LinearMap.ker (C z)
  let Li := gramSpan C ⊤ Ki
  let Lj := gramSpan C ⊤ Kj
  let T : Ki →ₗ[ℂ] Li := ((C z).comp Ki.subtype).codRestrict Li (fun y =>
    Submodule.subset_span ⟨z,Submodule.mem_top,y,y.2,rfl⟩)
  let S := LinearMap.range T
  intro hR
  have hA : Module.finrank ℂ A = 3 := by simpa using Module.finrank_eq_card_basis e
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro y hy
    apply Subtype.ext
    by_contra hny
    let R := LinearMap.ker (C.flip (y:B))
    have hdim := first_zero_fiber_at_most_line_in_dimension_three C hA htwo (y:B) hny
    have hX : Submodule.span ℂ {x} ≤ R := (Submodule.span_singleton_le_iff_mem _ _).mpr y.2
    have hdX : Module.finrank ℂ (Submodule.span ℂ {x}) = 1 := finrank_span_singleton (e.ne_zero 0)
    have heq : Submodule.span ℂ {x} = R :=
      Submodule.eq_of_le_of_finrank_eq hX (le_antisymm (Submodule.finrank_mono hX) (hdX ▸ hdim))
    have hh : z ∈ R := congrArg (fun q : Li => (q : E)) hy
    exact hz (heq.symm ▸ hh)
  have hS : Module.finrank ℂ S = Module.finrank ℂ Ki := (LinearEquiv.ofInjective T hi).finrank_eq.symm
  have hLi : Module.finrank ℂ Li = Module.finrank ℂ Ki+1 :=
    three_by_n_zero_component_image_dimension C Cp g e hE htwo hBi
  have hOrth (w : Lj) (s : S) : inner (𝕜 := ℂ) ((s : Li) : E) (w : E) = 0 := by
    obtain ⟨y,hy⟩ := s.2
    rw [←hy]
    change inner (𝕜 := ℂ) (C z (y : B)) (w:E) = 0
    have ker (v : E) (hv : v∈Lj) : ⟪C z (y:B),v⟫_ℂ=0 := by
      induction hv using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨v,_,b,hb,rfl⟩ := ha
        exact (orthog_of_product_zero g (show C z b=0 from hb) v y).1
      | zero => simp
      | add u v _ _ hu hv => simp [inner_add_right,hu,hv]
      | smul r u _ hu => simp [inner_smul_right,hu]
    exact ker w w.2
  have hp : LinearMap.range (Li.orthogonalProjection.toLinearMap.comp Lj.subtype) ≤ Sᗮ := by
    rintro _ ⟨w,rfl⟩
    apply (Submodule.mem_orthogonal S _).mpr
    intro s hs
    let s' : S := ⟨s,hs⟩
    have h := Li.orthogonalProjection_inner_eq_zero (w:E) (s:E) s.2
    have hh := hOrth w s'
    have hrev : inner (𝕜 := ℂ) (w:E) (s:E) = 0 := by
      rw [← inner_conj_symm,hh,map_zero]
    rw [inner_sub_left,hrev,zero_sub,neg_eq_zero] at h
    change inner (𝕜 := ℂ) (s:E) ((Li.orthogonalProjection (w:E) : Li):E) = 0
    rw [← inner_conj_symm,h,map_zero]
  have hd := S.finrank_add_finrank_orthogonal
  have hb := Submodule.finrank_mono hp
  apply Submodule.eq_of_le_of_finrank_eq hp
  have hPos : 0<Module.finrank ℂ (LinearMap.range (Li.orthogonalProjection.toLinearMap.comp Lj.subtype)) := by
    letI : Nontrivial (LinearMap.range (Li.orthogonalProjection.toLinearMap.comp Lj.subtype)) :=
      Submodule.nontrivial_iff_ne_bot.mpr hR
    exact Module.finrank_pos
  omega

#print axioms actual_nonzero_cross_projection_is_normal_to_slice
end PPTRank
