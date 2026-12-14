import Suite.RankV10ActualHomogeneousChart
import Suite.RankV10ActualSharedAxisHyperplane
namespace PPTRank
open scoped InnerProductSpace Matrix
/-- In a simultaneous orthonormal coordinate system, any axis omitted
from the actual orthogonal complement lies in the evaluated range. -/
theorem missing_normal_axis_in_actual_pencil_range
    {B F I J : Type*} [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (b : Basis I ℂ B) (e : OrthonormalBasis J ℂ F)
    (T U V : B →ₗ[ℂ] F) (x : Fin 2 → ℂ) (i : J) (S : Set J)
    (hS : (LinearMap.range (T+x 0 • U+x 1 • V))ᗮ = Submodule.span ℂ (e '' S))
    (hi : i∉S) :
    Pi.single i (1:ℂ) ∈ LinearMap.range
      ((affineCoordinatePencil b e.toBasis T U V).map (MvPolynomial.eval x)).mulVecLin := by
  classical
  let R := LinearMap.range (T+x 0 • U+x 1 • V)
  letI : FiniteDimensional ℂ F := FiniteDimensional.of_fintype_basis e.toBasis
  have hE : e i ∈ R := by
    rw [← Submodule.orthogonal_orthogonal R,show Rᗮ=Submodule.span ℂ (e '' S) from hS]
    have h : Submodule.span ℂ (e '' S) ≤ (ℂ ∙ e i)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have hji : i≠j := fun eq => hi (eq.symm ▸ hj)
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (e.orthonormal.2 hji)
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro u hu
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h hu))
  obtain ⟨v,hv⟩ := hE
  refine ⟨b.repr v,?_⟩
  rw [affine_coordinate_pencil_evaluates_to_slice]
  change ((LinearMap.toMatrix b e.toBasis (T+x 0 • U+x 1 • V)) *ᵥ (b.repr v : I → ℂ))=_
  rw [LinearMap.toMatrix_mulVec_repr,hv]
  funext j
  simp [Basis.repr_self,Pi.single_apply,Finsupp.single_apply]
#print axioms missing_normal_axis_in_actual_pencil_range
/-- If two different axes belong together to at most one node, then
every axis line containing two different nodes has a node off any
other axis line. -/
theorem two_distinct_axis_nodes_supply_an_off_axis_node
    {E I : Type*} (S : I → Set E) (e k : E) (hek : e≠k)
    (hpair : ∀ i j, e∈S i → k∈S i → e∈S j → k∈S j → i=j)
    (u v : I) (huv : u≠v) (hu : e∈S u) (hv : e∈S v) :
    ∃ i, (i=u ∨ i=v) ∧ e∈S i ∧ k∉S i := by
  by_cases hku : k∈S u
  · exact ⟨v,Or.inr rfl,hv,fun H => huv (hpair u v hu hku hv H)⟩
  · exact ⟨u,Or.inl rfl,hu,hku⟩
#print axioms two_distinct_axis_nodes_supply_an_off_axis_node
end PPTRank
