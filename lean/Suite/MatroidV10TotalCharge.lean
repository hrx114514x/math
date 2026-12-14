import Suite.MatroidClosureBudget
import Suite.MatroidTightTrace

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E Ω : Type} [Fintype E] [Fintype Ω] [DecidableEq E]

theorem weighted_marginal_identity (x g : E → ℝ) (μ : Ω → ℝ)
    (select : Ω → Finset E) (τ : ℝ)
    (hm : ∀ e, (∑ o ∈ Finset.univ.filter (fun o => e ∈ select o), μ o) = x e / τ) :
    (∑ o : Ω, μ o * rankLoad g (select o)) =
      (∑ e : E, g e * x e) / τ := by
  classical
  unfold rankLoad
  have hh (o : Ω) : rankLoad g (select o) = ∑ e : E, if e ∈ select o then g e else 0 := by
    unfold rankLoad
    rw [← Finset.sum_filter,Finset.filter_univ_mem]
  change (∑ o : Ω, μ o * rankLoad g (select o)) = _
  simp_rw [hh,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  have hFact :
      (∑ o : Ω, μ o * (if e ∈ select o then g e else 0)) =
      (∑ o ∈ Finset.univ.filter (fun o => e ∈ select o), μ o) * g e := by
    rw [Finset.sum_mul,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : e ∈ select o <;> simp [h]
  rw [hFact,hm]
  ring

/-- Exact transition from pointwise group and closure accounting, plus
    the expected omission bound, to the original total expected charge. -/
theorem expected_total_matroid_charge (x : E → ℝ) (I : Finset E) (μ : Ω → ℝ)
    (select : Ω → Finset E) (τ d : ℝ) (hτ : 0 < τ)
    (hμ : ∀ o, 0 ≤ μ o) (hNorm : ∑ o : Ω, μ o = 1)
    (hm : ∀ e, (∑ o ∈ Finset.univ.filter (fun o => e ∈ select o), μ o) = x e / τ)
    (s m omitted : Ω → ℝ)
    (hPointwise : ∀ o, (∑ e : E, x e) ≤ d * (select o).card +
      (∑ e ∈ select o, if e ∈ I then 1-d*x e else 0) + s o + m o + omitted o)
    (hOmit : (∑ o : Ω, μ o * omitted o) ≤ 2 * (∑ o : Ω, μ o * m o)) :
    (τ-d)*(∑ e : E, x e) ≤
      (∑ e ∈ I, x e*(1-d*x e)) + τ*(∑ o : Ω, μ o*(s o+3*m o)) := by
  classical
  let X := ∑ e : E, x e
  let b := fun e : E => if e ∈ I then 1-d*x e else 0
  let Δ := ∑ e ∈ I, x e*(1-d*x e)
  have hb := weighted_marginal_identity x b μ select τ hm
  have hbΔ : (∑ e : E, b e*x e) = Δ := by
    dsimp only [b,Δ]
    simp_rw [ite_mul,zero_mul,mul_comm (1-d*x _)]
    rw [← Finset.sum_filter,Finset.filter_univ_mem]
  rw [hbΔ] at hb
  have hsum : X ≤ d*(X/τ) + Δ/τ + (∑ o : Ω, μ o*s o) +
      (∑ o : Ω, μ o*m o) + (∑ o : Ω, μ o*omitted o) := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun o _ => mul_le_mul_of_nonneg_left (hPointwise o) (hμ o))
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at h
    have h0 : (∑ o : Ω, μ o*X) = X := by rw [← Finset.sum_mul,hNorm,one_mul]
    have h1 : (∑ o : Ω, μ o * (d * (select o).card)) = d * (X/τ) := by
      have hn := expected_selected_card x μ select τ hm
      rw [← hn,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    change X ≤ _ 
    -- Keep the terms separate without relying on normalization's rewrite order.
    have hbase : (∑ o : Ω, μ o * X) ≤
        (∑ o : Ω, μ o * (d * (select o).card + rankLoad b (select o) + s o + m o + omitted o)) :=
      Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (hPointwise o) (hμ o))
    rw [h0] at hbase
    simp only [mul_add,Finset.sum_add_distrib] at hbase
    rwa [h1,hb] at hbase
  have hstep : X ≤ d*(X/τ) + Δ/τ + (∑ o : Ω, μ o*(s o+3*m o)) := by
    have hh : (∑ o : Ω, μ o*(s o+3*m o)) =
        (∑ o : Ω, μ o*s o) + 3*(∑ o : Ω, μ o*m o) := by
      rw [Finset.mul_sum]
      simp only [mul_add,Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hh]
    linarith
  have hc := mul_le_mul_of_nonneg_right hstep hτ.le
  have hXτ : (X/τ)*τ = X := div_mul_cancel₀ X (ne_of_gt hτ)
  have hΔτ : (Δ/τ)*τ = Δ := div_mul_cancel₀ Δ (ne_of_gt hτ)
  change (τ-d)*X ≤ Δ + _
  rw [add_mul,add_mul,mul_assoc d,hXτ,hΔτ] at hc
  nlinarith only [hc]

#print axioms weighted_marginal_identity
#print axioms expected_total_matroid_charge
end
end MatroidBounds
