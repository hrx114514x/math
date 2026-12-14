import Suite.FKSExpectation
import Suite.FKSExchange

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable [DecidableEq C] [Fintype C]

/-- Finite union bound using edge marginals. No independence between the
event and the covering edge is needed. -/
theorem miss_probability_lower (p : Finset E → ℝ) (bad : Finset E)
    (hp : ∀ m, 0 ≤ p m) (hm : (∑ m, p m) = 1) :
    1-(∑ e ∈ bad, marginal p e) ≤
      ∑ m : Finset E, if Disjoint m bad then p m else 0 := by
  let d (e : E) : ℝ := if e ∈ bad then 1 else 0
  have hadd := expected_additive_statistic p d
  have hR : (∑ e, marginal p e*d e) = ∑ e ∈ bad, marginal p e := by
    simp only [d,mul_ite,mul_one,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hb : (∑ m : Finset E, if ¬ Disjoint m bad then p m else 0) ≤
      ∑ m : Finset E, p m * ∑ e ∈ m, d e := by
    apply Finset.sum_le_sum
    intro m _
    by_cases h : Disjoint m bad
    · simp only [h,not_true_eq_false,if_false]
      exact mul_nonneg (hp m) (Finset.sum_nonneg (fun e _ => by unfold d; split <;> norm_num))
    · rw [if_pos h]
      obtain ⟨e,he₁,he₂⟩ := Finset.not_disjoint_iff.mp h
      have hl : 1 ≤ ∑ e ∈ m, d e := by
        have hh := Finset.single_le_sum (f := d)
          (fun e _ => by unfold d; split <;> norm_num) he₁
        simpa [d,he₂] using hh
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hl (hp m)
  rw [hadd,hR] at hb
  have hsum : (∑ m : Finset E, if ¬ Disjoint m bad then p m else 0) +
      (∑ m : Finset E, if Disjoint m bad then p m else 0) = 1 := by
    rw [← hm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h : Disjoint m bad <;> simp [h]
  linarith only [hb,hsum]

/-- Section 6's conditional activation estimate for a fixed retained star.
The bad event is hitting either the center or an avoiding clique member. -/
theorem star_activation_probability (edges : E → Finset V)
    (p : Finset E → ℝ) (y : E → ℝ) (center : V) (avoid : Finset E)
    (hp : ∀ m, 0 ≤ p m) (hm : (∑ m, p m) = 1)
    (hy : ∀ e, marginal p e ≤ y e)
    (hcenter : (∑ e ∈ Finset.univ.filter (fun e => center ∈ edges e), y e) ≤ 2/3) :
    let w := ∑ e ∈ avoid, y e
    1/3-w ≤ ∑ m : Finset E,
      if Disjoint m ((Finset.univ.filter (fun e => center ∈ edges e)) ∪ avoid) then p m else 0 := by
  dsimp only
  let c := Finset.univ.filter (fun e => center ∈ edges e)
  have hz (e : E) : 0 ≤ marginal p e := by
    unfold marginal
    apply Finset.sum_nonneg
    intro m _
    split
    · exact hp m
    · exact le_rfl
  have hu := sum_union_le_nonneg (marginal p) hz c avoid
  have hl := Finset.sum_le_sum (s := c) (fun e _ => hy e)
  have hr := Finset.sum_le_sum (s := avoid) (fun e _ => hy e)
  have hh := miss_probability_lower p (c ∪ avoid) hp hm
  change (∑ e ∈ c, y e) ≤ 2/3 at hcenter
  change _ ≤ ∑ m : Finset E, if Disjoint m (c ∪ avoid) then p m else 0
  linarith only [hu,hl,hr,hh,hcenter]

/-- Dropping an additional activation condition in a nonnegative credit only
increases its expectation; the upper bound uses the unconditional marginal. -/
theorem credit_on_event_le_marginal (p : Finset E → ℝ) (event : Finset E → Prop)
    [DecidablePred event] (g : E) (k : ℝ)
    (hp : ∀ m, 0 ≤ p m) (hk : 0 ≤ k) :
    (∑ m : Finset E, if event m ∧ g ∈ m then p m*k else 0) ≤ k*marginal p g := by
  rw [marginal, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  by_cases h : g ∈ m <;> by_cases h' : event m
  · simp [h,h',mul_comm]
  · simp [h,h',mul_nonneg hk (hp m)]
  · simp [h,h']
  · simp [h,h']

#print axioms star_activation_probability
#print axioms credit_on_event_le_marginal
end
end FKS
