import Suite.FKS

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 150000
set_option linter.unusedSectionVars false

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Finite summation of an additive edge statistic over a matching law. -/
theorem expected_additive_statistic (p : Finset E → ℝ) (a : E → ℝ) :
    (∑ m : Finset E, p m * ∑ e ∈ m, a e) = ∑ e, marginal p e * a e := by
  simp only [Finset.mul_sum]
  calc
    _ = ∑ m : Finset E, ∑ e : E, if e ∈ m then p m * a e else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ e : E, ∑ m : Finset E, if e ∈ m then p m * a e else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [marginal, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      by_cases h : e ∈ m <;> simp [h]

theorem expected_card (p : Finset E → ℝ) :
    (∑ m : Finset E, p m * (m.card : ℝ)) = ∑ e, marginal p e := by
  simpa using expected_additive_statistic p (fun _ => (1 : ℝ))

/-- Section 6's two independent draws: link counts factor through each
side's edge marginals. The kernel `a` can be the 0/1 intersection matrix. -/
theorem expected_independent_links (p q : Finset E → ℝ) (a : E → E → ℝ) :
    (∑ s : Finset E, ∑ t : Finset E, p s * q t * (∑ e ∈ s, ∑ f ∈ t, a e f)) =
      ∑ e, ∑ f, marginal p e * marginal q f * a e f := by
  calc
    _ = ∑ t : Finset E, q t * (∑ s : Finset E, p s * (∑ e ∈ s, ∑ f ∈ t, a e f)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = ∑ t : Finset E, q t * (∑ e, marginal p e * (∑ f ∈ t, a e f)) := by
      simp_rw [expected_additive_statistic]
    _ = ∑ e, marginal p e * (∑ t : Finset E, q t * (∑ f ∈ t, a e f)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro f _
      ring
    _ = _ := by
      simp_rw [expected_additive_statistic, Finset.mul_sum, mul_assoc]

/-- Section 4's active-cap scalar inequality (after cross-intersection and
Cauchy–Schwarz have supplied the reciprocal bound). -/
theorem active_cap_lower (c L : ℝ) (hL : 0 < L) :
    (1-c)*(3*c-1) ≤ c^2/L + (1-c)^2*(L-1) := by
  have hidentity : c^2/L + (1-c)^2*(L-1) - (1-c)*(3*c-1) =
      (c-(1-c)*L)^2/L := by
    field_simp
    ring
  have h0 := div_nonneg (sq_nonneg (c-(1-c)*L)) hL.le
  linarith only [hidentity,h0]

end
end FKS
