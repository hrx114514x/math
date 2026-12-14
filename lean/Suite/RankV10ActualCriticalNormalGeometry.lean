import Suite.RankV10ActualSegreNormalChartRanges
import Suite.RankV10ActualCriticalNormalRank
import Suite.RankV10SubmoduleSumCoordinateEquivalence
namespace PPTRank
open scoped InnerProductSpace

/-- Actual geometric input at a genuine critical crossed-Gram zero:
the pivot charts, true tangent and normal second spaces, injection of
the normal Jacobian, and both exact finite dimension identities. -/
theorem critical_crossed_gram_actual_normal_chart_geometry
    {A B E E' : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (g : CrossGram (fun a b => C a b) Cp)
    (full : ∀ x,(∀ y,C x y=0)→x=0)
    (max : ∀ y,y≠0→Module.finrank ℂ (LinearMap.ker (C.flip y))≤1)
    (critical : Module.finrank ℂ E+2=Module.finrank ℂ A+Module.finrank ℂ B)
    (x : A) (y : B) (lx : A→ₗ[ℂ] ℂ) (ly : B→ₗ[ℂ] ℂ)
    (hx : lx x=1) (hy : ly y=1) (hz : C x y=0) :
    ∃ T N : Submodule ℂ B,
      T=(LinearMap.ker (C x))⊓LinearMap.ker ly ∧
      N⊔T=LinearMap.ker ly ∧ Disjoint N T ∧
      Function.Injective (segreSeparatedNormalMatrix C (LinearMap.ker lx) N x y 0) ∧
      Module.finrank ℂ ((LinearMap.ker lx)×N)+Module.finrank ℂ T=Module.finrank ℂ E ∧
      Module.finrank ℂ A≤Module.finrank ℂ ((LinearMap.ker lx)×N) := by
  have hx0 : x≠0 := fun H => by rw [H,map_zero] at hx; exact zero_ne_one hx
  have hy0 : y≠0 := fun H => by rw [H,map_zero] at hy; exact zero_ne_one hy
  have hS : Submodule.span ℂ {x}≤LinearMap.ker (C.flip y) := by
    apply Submodule.span_le.mpr
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact hz
  have hSd := max y hy0
  have hDim : Module.finrank ℂ (Submodule.span ℂ {x})=1 := finrank_span_singleton hx0
  have hXeq : Submodule.span ℂ {x}=LinearMap.ker (C.flip y) :=
    Submodule.eq_of_le_of_finrank_le hS (hDim.symm ▸ hSd)
  have hXcomp : IsCompl (LinearMap.ker lx) (LinearMap.ker (C.flip y)) := by
    rw [←hXeq]
    exact (normalized_projective_chart_kernel_complements_pivot lx x hx).symm
  obtain ⟨T,N,hT,hSup,hN,hND⟩ :=
    actual_segre_vertical_chart_normal_complements_full_zero_fiber ly y hy
      (LinearMap.ker (C x)) hz
  have hSup' : N⊔T=LinearMap.ker ly := by rw [sup_comm,hSup]
  have hJac := segre_chart_normal_matrix_at_center_injective C Cp g x y hz
    (LinearMap.ker lx) N hXcomp.disjoint hN.disjoint
  refine ⟨T,N,hT,hSup',hND.symm,hJac,?_,?_⟩
  · have hA := Submodule.finrank_add_eq_of_isCompl
      (normalized_projective_chart_kernel_complements_pivot lx x hx)
    rw [hDim] at hA
    have hB := Submodule.finrank_add_eq_of_isCompl
      (normalized_projective_chart_kernel_complements_pivot ly y hy)
    rw [finrank_span_singleton hy0] at hB
    have hN := (submoduleDirectSumCoordinateEquiv N T (LinearMap.ker ly) hSup' hND.symm).finrank_eq
    rw [Module.finrank_prod] at hN ⊢
    omega
  · have hR := (critical_crossed_gram_actual_normal_rank_cutoff C Cp g full max x y hx0 hy0 hz).2
    rw [←actual_segre_chart_normal_matrix_range_eq_differential C x y (LinearMap.ker lx) N hXcomp hN,
      LinearMap.finrank_range_of_inj hJac] at hR
    exact hR

#print axioms critical_crossed_gram_actual_normal_chart_geometry
end PPTRank
