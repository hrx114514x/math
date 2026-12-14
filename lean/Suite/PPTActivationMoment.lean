import Suite.PPTActivationColumns
import Suite.PPTActivationPower
import Mathlib.Analysis.Normed.Operator.Banach

open scoped BigOperators
namespace PPTActivationMoment
noncomputable section
local instance (priority := low) (p : Prop) : Decidable p := Classical.propDecidable p

variable {X A : Type*} [Fintype X] [Nonempty X] [NormedRing A] [NormedAlgebra ℝ A]

/-- The arbitrary-table moment calculation for the noncommuting normed
operators themselves. The only remaining input is the local product norm
bound for each question array; the averaging and r-fold expansion occur
inside this theorem, not as hypotheses. -/
theorem uniform_mean_moment {r k : ℕ} (target : Fin r → X) (γ : ℝ)
    (P : (Fin k → X) → A)
    (hlocal : ∀ u : Fin r → Fin k → X,
      ‖PPTActivationPower.wordProduct r (P ∘ u)‖ ≤
        ∏ j : Fin k, if (fun i => u i j) = target then γ else 1) :
    ‖(((Fintype.card X : ℝ)^k)⁻¹ • ∑ q, P q)^r‖ ≤
      (1 - (1-γ)/(Fintype.card X : ℝ)^r)^k := by
  classical
  let N := (Fintype.card X : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α:=X))
  let term := fun u : Fin r → Fin k → X => ‖PPTActivationPower.wordProduct r (P ∘ u)‖
  have hterm := PPTActivationColumns.arbitrary_table_average target γ term hlocal
  change _ ≤ (1 - (1-γ)/N^r)^k
  calc
    _ = ‖∑ u : Fin r → Fin k → X, PPTActivationPower.wordProduct r (P ∘ u)‖ / N^(r*k) := by
      change ‖((N^k)⁻¹ • ∑ q, P q)^r‖ = _
      rw [smul_pow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_pow, ← pow_mul, mul_comm k r, PPTActivationPower.sum_wordProduct, div_eq_mul_inv]
      ring
    _ ≤ (∑ u, term u) / N^(r*k) := div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ _ := hterm

#print axioms uniform_mean_moment
end
end PPTActivationMoment
