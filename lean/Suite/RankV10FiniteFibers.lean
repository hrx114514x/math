import Suite.RankV10RectangleRankDrop
import Suite.RankV10TransversePlane

namespace PPTRank
set_option maxHeartbeats 1000000

/-- The exact source implication from a finite rectangle normal form:
as the nonzero second input varies, its first kernel is one of the
finitely many listed first factors. It uses that a complex vector space
cannot be a finite union of proper linear subspaces. -/
theorem first_kernel_is_one_of_finite_rectangle_factors
    {H V F I : Type*} [Fintype I] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
    (N : H →ₗ[ℂ] V →ₗ[ℂ] F)
    (W : I → Submodule ℂ H) (T : I → Submodule ℂ V)
    (zeroRect : ∀ i (h : H), h ∈ W i → ∀ v : V, v ∈ T i → N h v = 0)
    (cover : ∀ h v, v ≠ 0 → N h v = 0 → ∃ i, h ∈ W i ∧ v ∈ T i)
    (v : V) (hv : v ≠ 0) :
    ∃ i, v ∈ T i ∧ LinearMap.ker (N.flip v) = W i := by
  classical
  let K := LinearMap.ker (N.flip v)
  let I₀ := {i : I // v ∈ T i}
  let Wi (i : I₀) := (W i.1).comap K.subtype
  have hle (i : I₀) : W i.1 ≤ K :=
    fun h hh => LinearMap.mem_ker.mpr (zeroRect i.1 h hh v i.2)
  apply Classical.byContradiction
  intro h
  have hp (i : I₀) : Wi i < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro he
    have hk : K ≤ W i.1 := by
      intro w hw
      let w' : K := ⟨w,hw⟩
      have hw' : w' ∈ Wi i := by rw [he]; exact Submodule.mem_top
      exact hw'
    exact h ⟨i.1,i.2,le_antisymm hk (hle i)⟩
  obtain ⟨x,hx⟩ := outside_finitely_many_proper_subspaces Wi hp
  obtain ⟨i,hi,ht⟩ := cover x.1 v hv (LinearMap.mem_ker.mp x.2)
  exact hx ⟨i,ht⟩ hi

#print axioms first_kernel_is_one_of_finite_rectangle_factors
end PPTRank
