import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Suite.RankV10ThreeByNZeroComponentDimension
namespace PPTRank
set_option maxHeartbeats 3100000
/-- A square pencil in a fixed nonzero range necessarily has a finite
eigenvalue. This realizes projective image separation without having
to choose rational normal-curve coefficient coordinates. -/
theorem same_range_has_actual_eigenpair
    {B E : Type*} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B] [Nontrivial B]
    [AddCommGroup E] [Module ℂ E] (U V : B →ₗ[ℂ] E)
    (hu : Function.Injective U) (hV : LinearMap.range V≤LinearMap.range U) :
    ∃ r : ℂ, ∃ b : B, b≠0 ∧ V b=r • U b := by
  let W := V.codRestrict (LinearMap.range U) (fun b => hV ⟨b,rfl⟩)
  let U' := LinearEquiv.ofInjective U hu
  let T : Module.End ℂ B := U'.symm.toLinearMap.comp W
  obtain ⟨r,hr⟩ := T.exists_eigenvalue
  obtain ⟨b,hb⟩ := hr.exists_hasEigenvector
  refine ⟨r,b,(Module.End.hasEigenvector_iff.mp hb).2,?_⟩
  have H := congrArg U' (Module.End.HasEigenvector.apply_eq_smul hb)
  have He := congrArg Subtype.val H
  change (U' (U'.symm (W b)):E) = (U' (r • b):E) at He
  rw [LinearEquiv.apply_symm_apply,map_smul] at He
  exact He

/-- Exact original source direction–range implication: for a nonzero
old zero fiber B_x, equality of two genuine restricted image ranges
is equivalent to collinearity of their first projective directions. -/
theorem actual_first_zero_fiber_direction_is_determined_by_image
    {A B E : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup E] [Module ℂ E]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (hA : Module.finrank ℂ A=3)
    (htwo : ∀ b : B, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (x z w : A) (hx : x≠0) (hz : z∉Submodule.span ℂ {x}) (hw : w∉Submodule.span ℂ {x})
    (hK : LinearMap.ker (C x)≠⊥) :
    let K := LinearMap.ker (C x)
    LinearMap.range ((C z).comp K.subtype)=LinearMap.range ((C w).comp K.subtype) ↔
      w∈Submodule.span ℂ ({x,z}:Set A) := by
  classical
  dsimp only
  let K := LinearMap.ker (C x)
  let U := (C z).comp K.subtype
  let V := (C w).comp K.subtype
  letI : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK
  have hc (b : K) (hb : b≠0) : LinearMap.ker (C.flip (b:B))=Submodule.span ℂ {x} := by
    have hb0 : (b:B)≠0 := fun H => hb (Subtype.ext H)
    have hr := first_zero_fiber_at_most_line_in_dimension_three C hA htwo (b:B) hb0
    have hL : Submodule.span ℂ {x}≤LinearMap.ker (C.flip (b:B)) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr b.2
    have hE := (finrank_span_singleton (K:=ℂ) hx)
    exact (Submodule.eq_of_le_of_finrank_eq hL
      (le_antisymm (Submodule.finrank_mono hL) (hE.symm ▸ hr))).symm
  have hInject : Function.Injective U := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro b hb
    exact Classical.byContradiction fun h0 => hz ((hc b h0) ▸
      (show z ∈ LinearMap.ker (C.flip (b:B)) from hb))
  change LinearMap.range U=LinearMap.range V ↔ _
  constructor
  · intro H
    obtain ⟨r,b,hb,he⟩ := same_range_has_actual_eigenpair U V hInject H.ge
    have hg : w-r • z∈LinearMap.ker (C.flip (b:B)) := by
      apply LinearMap.mem_ker.mpr
      change C (w-r • z) (b:B)=0
      rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
      exact sub_eq_zero.mpr he
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp ((hc b hb) ▸ hg)
    exact Submodule.mem_span_pair.mpr ⟨s,r,by rw [hs]; abel⟩
  · intro H
    obtain ⟨s,t,ht⟩ := Submodule.mem_span_pair.mp H
    have htn : t≠0 := by
      intro H
      apply hw
      exact Submodule.mem_span_singleton.mpr ⟨s,by simpa [H] using ht⟩
    have hv : V=t • U := by
      apply LinearMap.ext
      intro b
      change C w (b:B)=t • C z (b:B)
      rw [←ht,map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        LinearMap.smul_apply,show C x (b:B)=0 from b.2,smul_zero,zero_add]
    rw [hv,LinearMap.range_smul _ _ htn]
#print axioms same_range_has_actual_eigenpair
#print axioms actual_first_zero_fiber_direction_is_determined_by_image
end PPTRank
