import Suite.RankCompression
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace PPTRank
set_option maxHeartbeats 1000000

/-- Connection of the finite-rectangle product-zero description to the
simultaneous-shift codimension hypothesis. Discard rectangles with zero
second factor. Every other first space lies in the kernel of an actual
second-direction slice, so absence of rank-zero and rank-one slices
gives the finite codimension-two cover. Does not assume every lost-rank
parameter is already covered by first spaces. -/
theorem codim_two_rank_drop_cover_of_finite_zero_rectangles
    {H V F I : Type*} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
    (N : H →ₗ[ℂ] V →ₗ[ℂ] F)
    (W : I → Submodule ℂ H) (T : I → Submodule ℂ V)
    (zeroRect : ∀ i (h : H), h ∈ W i → ∀ v : V, v ∈ T i → N h v = 0)
    (cover : ∀ h v, v ≠ 0 → N h v = 0 → ∃ i, h ∈ W i ∧ v ∈ T i)
    (narrow : ∀ v : V, v ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (N.flip v))) :
    (∀ i : {i // T i ≠ ⊥}, Module.finrank ℂ (W i.1) + 2 ≤ Module.finrank ℂ H) ∧
    (∀ h, ¬Function.Injective (N h) → ∃ i : {i // T i ≠ ⊥}, h ∈ W i.1) := by
  refine ⟨?_,?_⟩
  · intro i
    obtain ⟨v,hv,hvn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot i.2
    have hsub : W i.1 ≤ LinearMap.ker (N.flip v) :=
      fun h hh => LinearMap.mem_ker.mpr (zeroRect i.1 h hh v hv)
    have hk := Submodule.finrank_mono hsub
    have hdim := (N.flip v).finrank_range_add_finrank_ker
    have hn := narrow v hvn
    omega
  · intro h hh
    have hker : LinearMap.ker (N h) ≠ ⊥ := by
      intro hz
      exact hh (LinearMap.ker_eq_bot.mp hz)
    obtain ⟨v,hv,hvn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    obtain ⟨i,hi,ht⟩ := cover h v hvn (LinearMap.mem_ker.mp hv)
    have hT : T i ≠ ⊥ := by intro he; exact hvn (by simpa only [he,Submodule.mem_bot] using ht)
    exact ⟨⟨i,hT⟩,hi⟩

#print axioms codim_two_rank_drop_cover_of_finite_zero_rectangles
end PPTRank
