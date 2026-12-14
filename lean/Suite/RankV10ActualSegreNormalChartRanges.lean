import Suite.RankV10ActualCriticalSegreNormalDecomposition
import Suite.RankV10CleanSegreChartFactorization
namespace PPTRank
open scoped InnerProductSpace

/-- A vertical chart normal complement is also a complement to the
full second zero fiber in the original vector space. -/
theorem actual_segre_vertical_chart_normal_complements_full_zero_fiber
    {B : Type*} [AddCommGroup B] [Module ℂ B]
    (l : B→ₗ[ℂ] ℂ) (y : B) (hy : l y=1) (K : Submodule ℂ B) (hyK : y∈K) :
    ∃ T N : Submodule ℂ B,T=K⊓LinearMap.ker l ∧
      T⊔N=LinearMap.ker l ∧ IsCompl N K ∧ Disjoint T N := by
  obtain ⟨T,N,hT,hTN,hNK,hDis⟩ :=
    chosen_projective_chart_vertical_tangent_and_normal_split l y hy K hyK
  refine ⟨T,N,hT,hTN,isCompl_iff.mpr ⟨hNK,?_⟩,hDis⟩
  apply codisjoint_iff.mpr
  have hL : Submodule.span ℂ {y}≤K := Submodule.span_le.mpr (by
    intro z hz
    simpa only [Set.mem_singleton_iff.mp hz] using hyK)
  have hTop := (normalized_projective_chart_kernel_complements_pivot l y hy).sup_eq_top
  rw [←hTN,←sup_assoc] at hTop
  exact top_unique (hTop ▸ sup_le
    (sup_le (hL.trans le_sup_right) (hT.le.trans (inf_le_left.trans le_sup_right))) le_sup_left)

/-- The true centered normal matrix has the entire differential
range, since the omitted directions are exactly kernel directions.
Thus its injectivity comes with the precise normal rank. -/
theorem actual_segre_chart_normal_matrix_range_eq_differential
    {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (x : A) (y : B)
    (L : Submodule ℂ A) (N : Submodule ℂ B)
    (hL : IsCompl L (LinearMap.ker (C.flip y)))
    (hN : IsCompl N (LinearMap.ker (C x))) :
    LinearMap.range (segreSeparatedNormalMatrix C L N x y 0)=
      LinearMap.range (productBilinearDifferential C x y) := by
  apply le_antisymm
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    refine ⟨(a,b),?_⟩
    change C a y+C x b=C a (y+0)+C x b
    rw [add_zero]
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    have ha : a∈L⊔LinearMap.ker (C.flip y) := hL.sup_eq_top.symm ▸ Submodule.mem_top
    have hb : b∈N⊔LinearMap.ker (C x) := hN.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨a₁,ha₁,a₂,ha₂,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨b₁,hb₁,b₂,hb₂,rfl⟩ := Submodule.mem_sup.mp hb
    refine ⟨(⟨a₁,ha₁⟩,⟨b₁,hb₁⟩),?_⟩
    change C a₁ (y+0)+C x b₁=C (a₁+a₂) y+C x (b₁+b₂)
    have ha₂' : C a₂ y=0 := ha₂
    have hb₂' : C x b₂=0 := hb₂
    rw [add_zero,C.map_add,LinearMap.add_apply,(C x).map_add,ha₂',hb₂',add_zero,add_zero]

#print axioms actual_segre_vertical_chart_normal_complements_full_zero_fiber
#print axioms actual_segre_chart_normal_matrix_range_eq_differential
end PPTRank
