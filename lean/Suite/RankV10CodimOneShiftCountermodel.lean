import Suite.RankV10OriginalThreeD
import Suite.RankV10OriginalThreeDSaturation
import Suite.RankV10ProductFreeRankOne
import Suite.RankV10ExactProductDeletionBudget
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
namespace PPTRank
set_option maxHeartbeats 5500000


/-- A genuinely homogeneous linear one-column system: generic
pointwise solvability and uniqueness do not give a constant shift
when rank loss occurs on a hyperplane. The actual rank-loss set is
exactly the first-coordinate-zero hyperplane. -/
theorem homogeneous_pointwise_shift_not_constant_at_codim_one :
    let A : ℂ × ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ :=
      (LinearMap.lsmul ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)
    let b : ℂ × ℂ →ₗ[ℂ] ℂ := LinearMap.snd ℂ ℂ ℂ
    (∀ h, Function.Injective (A h) ↔ h.1≠0) ∧
    (∀ h, Function.Injective (A h) → ∃ x, A h x=b h) ∧
    (¬∃ x, ∀ h, Function.Injective (A h) → A h x=b h) := by
  dsimp only
  constructor
  · intro h
    constructor
    · intro hinj h0
      have H : (LinearMap.lsmul ℂ ℂ (LinearMap.fst ℂ ℂ ℂ h)) 1 =
          (LinearMap.lsmul ℂ ℂ (LinearMap.fst ℂ ℂ ℂ h)) 0 := by
        change h.1*1=h.1*0
        simp [h0]
      exact one_ne_zero (hinj H)
    · intro hn x y he
      change h.1*x=h.1*y at he
      exact mul_left_cancel₀ hn he
  · constructor
    · intro h hinj
      have hn : h.1≠0 := by
        intro H
        apply (one_ne_zero : (1:ℂ)≠0)
        apply hinj
        change h.1*1=h.1*0
        simp [H]
      refine ⟨h.2/h.1,?_⟩
      change h.1*(h.2/h.1)=h.2
      rw [mul_comm,div_mul_cancel₀ _ hn]
    · rintro ⟨x,h⟩
      have H0 := h (1,0) (by
        intro u v he
        change 1*u=1*v at he
        simpa using he)
      have H1 := h (1,1) (by
        intro u v he
        change 1*u=1*v at he
        simpa using he)
      change (1:ℂ)*x=0 at H0
      change (1:ℂ)*x=1 at H1
      exact zero_ne_one (H0.symm.trans H1)

#print axioms homogeneous_pointwise_shift_not_constant_at_codim_one

end PPTRank
