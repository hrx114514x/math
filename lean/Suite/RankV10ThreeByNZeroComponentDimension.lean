import Suite.RankV10ProductFreePencilDimension
import Suite.RankV10GlobalDifferentialImpliesBirank
import Mathlib.Analysis.InnerProductSpace.Projection

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 2300000

/-- The actual Gram image of a nontrivial second zero fiber at a first
direction of a three-by-n state has dimension k+1 when the ambient target
has dimension n+1. The lower half is a two-slice eigenvector argument,
not a projective-dimension hypothesis. -/
theorem three_by_n_zero_component_image_dimension
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (e : Basis (Fin 3) ℂ A)
    (hE : Module.finrank ℂ E = Module.finrank ℂ B + 1)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (hBi : LinearMap.ker (C (e 0)) ≠ ⊥) :
    Module.finrank ℂ (gramSpan C ⊤ (LinearMap.ker (C (e 0)))) =
      Module.finrank ℂ (LinearMap.ker (C (e 0))) + 1 := by
  classical
  let x := e 0
  let Bi := LinearMap.ker (C x)
  let L := gramSpan C ⊤ Bi
  letI : Nontrivial Bi := Submodule.nontrivial_iff_ne_bot.mpr hBi
  have hA : Module.finrank ℂ A = 3 := by simpa using Module.finrank_eq_card_basis e
  have kernel_line (b : Bi) (hb : (b:B) ≠ 0) :
      LinearMap.ker (C.flip (b:B)) = Submodule.span ℂ {x} := by
    let K := LinearMap.ker (C.flip (b:B))
    let X := Submodule.span ℂ {x}
    have hx : x ≠ 0 := e.ne_zero 0
    have hk := first_zero_fiber_at_most_line_in_dimension_three C hA htwo b hb
    have hX : Module.finrank ℂ X = 1 := finrank_span_singleton hx
    have hle : X ≤ K := by
      apply Submodule.span_le.mpr
      intro y hy
      have hy' : y = x := hy
      subst y
      exact b.2
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (hX ▸ hk))).symm
  let P (a : A) : Bi →ₗ[ℂ] L :=
    ((C a).comp Bi.subtype).codRestrict L (fun b =>
      Submodule.subset_span ⟨a,Submodule.mem_top,b,b.2,rfl⟩)
  have hs : Function.Injective (P (e 1)) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro b hb
    apply Classical.byContradiction
    intro h
    have hb' : (b:B) ≠ 0 := fun hb' => h (Subtype.ext hb')
    have hC : C (e 1) b = 0 := congrArg Subtype.val hb
    have hm : e 1 ∈ Submodule.span ℂ {x} := kernel_line b hb' ▸
      (show e 1 ∈ LinearMap.ker (C.flip (b:B)) from hC)
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
    have he := congrArg (fun a => e.repr a 1) hr
    simp [x,map_smul] at he
  have hT (r : ℂ) : Function.Injective (P (e 2)-r • P (e 1)) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro b hb
    apply Classical.byContradiction
    intro h
    have hb' : (b:B) ≠ 0 := fun hb' => h (Subtype.ext hb')
    have hC : C (e 2-r • e 1) b = 0 := by
      have ht := congrArg Subtype.val hb
      change C (e 2) b - r • C (e 1) b = 0 at ht
      simpa only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply] using ht
    have hm : e 2-r • e 1 ∈ Submodule.span ℂ {x} := kernel_line b hb' ▸
      (show e 2-r • e 1 ∈ LinearMap.ker (C.flip (b:B)) from hC)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    have he := congrArg (fun a => e.repr a 2) hc
    simp [x,map_smul] at he
  have hLower := product_free_two_slice_target_dimension (P (e 1)) (P (e 2)) hs hT
  let R := LinearMap.range (C x)
  have hUpper : L ≤ Rᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,_,b,hb,rfl⟩
    apply (Submodule.mem_orthogonal R _).mpr
    rintro _ ⟨v,rfl⟩
    exact (orthog_of_product_zero g (show C x b = 0 from hb) a v).1
  have hR := Submodule.finrank_add_finrank_orthogonal R
  have hn := (C x).finrank_range_add_finrank_ker
  have hm := Submodule.finrank_mono hUpper
  change Module.finrank ℂ L = Module.finrank ℂ Bi + 1
  change Module.finrank ℂ R + Module.finrank ℂ Bi = Module.finrank ℂ B at hn
  omega

#print axioms three_by_n_zero_component_image_dimension
end PPTRank
