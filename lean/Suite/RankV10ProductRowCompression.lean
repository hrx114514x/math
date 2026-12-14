import Suite.RankCompression

namespace PPTRank

open scoped InnerProductSpace

variable {A B E : Type*}
variable [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
variable [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Compressing away the first factor of a nonzero product row removes at least one
Gram direction and preserves **all** second support when opposite slices have rank ≥ 2. -/
theorem product_row_hyperplane_drop
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) {u : E}
    {lam : A →ₗ[ℂ] ℂ} {beta : B →ₗ[ℂ] ℂ}
    (hu : u ≠ 0) (hfull : gramSpan C ⊤ ⊤ = ⊤)
    (hrow : ∀ a b, ⟪u,C a b⟫_ℂ = lam a * beta b)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b))) :
    zeroFiber C (LinearMap.ker lam) = ⊥ ∧
    Module.finrank ℂ (gramSpan C (LinearMap.ker lam) ⊤) <
      Module.finrank ℂ (gramSpan C ⊤ ⊤) := by
  have hf : zeroFiber C (LinearMap.ker lam) = ⊥ := by
    apply le_antisymm _ bot_le
    intro b hb
    rw [Submodule.mem_bot]
    by_contra hn
    have hk : LinearMap.ker lam ≤ LinearMap.ker (C.flip b) := by
      intro a ha
      exact mem_zeroFiber.mp hb a ha
    have hkm := Submodule.finrank_mono hk
    have hrd := (C.flip b).finrank_range_add_finrank_ker
    have hld := lam.finrank_range_add_finrank_ker
    have hle : Module.finrank ℂ (LinearMap.range lam) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range lam)
    have hh := htwo b hn
    omega
  refine ⟨hf, Submodule.finrank_lt_finrank_of_lt ?_⟩
  rw [hfull]
  let f : E →ₗ[ℂ] ℂ := (innerSL ℂ u).toLinearMap
  have hs : gramSpan C (LinearMap.ker lam) ⊤ ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,_,rfl⟩
    apply LinearMap.mem_ker.mpr
    change ⟪u,C a b⟫_ℂ = 0
    rw [hrow, LinearMap.mem_ker.mp ha, zero_mul]
  refine lt_of_le_of_lt hs (lt_of_le_of_ne le_top ?_)
  intro he
  have hk : u ∈ LinearMap.ker f := he.symm ▸ Submodule.mem_top
  have hz : ⟪u,u⟫_ℂ = 0 := LinearMap.mem_ker.mp hk
  exact hu ((@inner_self_eq_zero ℂ _ _ _ _).mp hz)

/-- The same geometric operation reduces the PPT surplus by at least one. The
lower local-rank inequality is only used to remove truncated subtraction. -/
theorem product_row_hyperplane_surplus_drop
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) {u : E}
    {lam : A →ₗ[ℂ] ℂ} {beta : B →ₗ[ℂ] ℂ}
    (hu : u ≠ 0) (hfull : gramSpan C ⊤ ⊤ = ⊤)
    (hrow : ∀ a b, ⟪u,C a b⟫_ℂ = lam a * beta b)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (hlocal : localRankB C (LinearMap.ker lam) ≤
      Module.finrank ℂ (gramSpan C (LinearMap.ker lam) ⊤)) :
    surplus C (LinearMap.ker lam) + 1 ≤ surplus C ⊤ := by
  obtain ⟨hf, hd⟩ := product_row_hyperplane_drop C hu hfull hrow htwo
  have ht : zeroFiber C ⊤ = ⊥ :=
    le_antisymm (hf ▸ zeroFiber_antitone C (show LinearMap.ker lam ≤ ⊤ from le_top)) bot_le
  unfold surplus at *
  have hEq : localRankB C (LinearMap.ker lam) = localRankB C ⊤ := by
    unfold localRankB
    rw [hf, ht]
  rw [hEq] at hlocal ⊢
  omega

#print axioms product_row_hyperplane_drop
#print axioms product_row_hyperplane_surplus_drop

end PPTRank
