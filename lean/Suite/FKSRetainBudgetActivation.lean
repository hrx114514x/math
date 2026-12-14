import Suite.FKSStarProbability

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Paying a deterministic deficit by a nonnegative, event-dependent loss.
The event and the loss need not be independent (and generally are not). -/
theorem activated_deficit_paid (p : Finset E → ℝ) (active : Finset E → Prop) [DecidablePred active]
    (g : Finset E → ℝ) (b q : ℝ) (hq : 0 < q) (hp : ∀ t, 0 ≤ p t)
    (hprob : q ≤ ∑ t, if active t then p t else 0)
    (hg : ∀ t, active t → 0 ≤ g t)
    (hb : ∀ t, active t → b ≤ q*g t) :
    b ≤ ∑ t, p t * (if active t then g t else 0) := by
  by_cases h0 : b ≤ 0
  · exact h0.trans (Finset.sum_nonneg (fun t _ =>
      mul_nonneg (hp t) (by split; exact hg t ‹_›; exact le_rfl)))
  have hb0 : 0 ≤ b/q := div_nonneg (le_of_not_ge h0) hq.le
  have hpoint (t : Finset E) :
      (if active t then p t else 0) * (b/q) ≤ p t * (if active t then g t else 0) := by
    by_cases H : active t
    · rw [if_pos H, if_pos H]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hq).mpr (by
        rw [mul_comm]; exact hb t H)) (hp t)
    · simp [H]
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset E))) (fun t _ => hpoint t)
  rw [← Finset.sum_mul] at H
  have hmul := mul_le_mul_of_nonneg_right hprob hb0
  have heq : q * (b/q) = b := by field_simp
  rw [heq] at hmul
  exact hmul.trans H

/-- The real probability of missing the center and all avoiding members
pays an actual section-6 local residual estimate after multiplying by
a nonnegative expected loss. -/
theorem active_star_deficit_paid (edges : E → Finset V) (p : Finset E → ℝ)
    (y : E → ℝ) (center : V) (avoid : Finset E) (g : Finset E → ℝ) (b : ℝ)
    (hp : ∀ m, 0 ≤ p m) (hm : (∑ m, p m) = 1) (hy : ∀ e, marginal p e ≤ y e)
    (hcenter : (∑ e ∈ Finset.univ.filter (fun e => center ∈ edges e), y e) ≤ 2/3)
    (hq : (∑ e ∈ avoid, y e) < 1/3)
    (hg : ∀ t, Disjoint t ((Finset.univ.filter fun e => center ∈ edges e) ∪ avoid) → 0 ≤ g t)
    (hb : ∀ t, Disjoint t ((Finset.univ.filter fun e => center ∈ edges e) ∪ avoid) →
      b ≤ (1/3-(∑ e ∈ avoid, y e))*g t) :
    b ≤ ∑ t, p t *
      (if Disjoint t ((Finset.univ.filter fun e => center ∈ edges e) ∪ avoid) then g t else 0) := by
  have hp' := star_activation_probability edges p y center avoid hp hm hy hcenter
  exact activated_deficit_paid p (fun t => Disjoint t
      ((Finset.univ.filter fun e => center ∈ edges e) ∪ avoid))
    g b (1/3-(∑ e ∈ avoid, y e)) (sub_pos.mpr hq) hp hp' hg hb

#print axioms activated_deficit_paid
#print axioms active_star_deficit_paid
end
end FKS
