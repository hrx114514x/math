import Suite.RankResidualSaturation

namespace PPTRank
set_option maxHeartbeats 1000000

/-- When the external strictly negative subspace uses all residual
dimensions, the uncorrected inner difference is nonnegative.
The proof cancels any proposed negative inner vector's residual using
the actual onto map on the saturated external test space. -/
theorem saturated_external_negative_space_forces_inner_nonneg
    {K X R : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup R] [Module K R] [FiniteDimensional K R]
    (S I : Submodule K X) [FiniteDimensional K S]
    (N : X →ₗ[K] R) (q : X → ℝ) (hzero : q 0 = 0)
    (nonnegative : ∀ z, N z = 0 → 0 ≤ q z)
    (negative : ∀ z ∈ S, z ≠ 0 → q z < 0)
    (orthogonal : ∀ s ∈ S, ∀ i ∈ I, q (s+i)=q s+q i)
    (saturated : Module.finrank K S = Module.finrank K R) :
    ∀ i ∈ I, 0 ≤ q i := by
  let NS := N.comp S.subtype
  have hinj : Function.Injective NS := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    by_contra h
    exact (not_lt_of_ge (nonnegative x.1 (LinearMap.mem_ker.mp hx))) (negative x.1 x.2 h)
  have onto : Function.Surjective NS :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank saturated).mp hinj
  intro i hi
  obtain ⟨s,hs⟩ := onto (-N i)
  have hs0 : q s.1 ≤ 0 := by
    by_cases hz : s.1 = 0
    · rw [hz,hzero]
    · exact (negative s.1 s.2 hz).le
  have ho : N (s.1+i)=0 := by
    change N s.1 = -N i at hs
    rw [map_add,hs,neg_add_cancel]
  have h := nonnegative _ ho
  rw [orthogonal _ s.2 _ hi] at h
  linarith

#print axioms saturated_external_negative_space_forces_inner_nonneg
end PPTRank
