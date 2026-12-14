import Suite.FKSCriticalFinish
import Suite.FKSRetainBudgetExpected

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem budgetSurplus_eq_closed (ed : E → Finset V) (x : E → ℝ) :
    budgetSurplus ed x = closedSurplus ed (discountMap ed x) := by
  classical
  unfold budgetSurplus closedSurplus
  let y := edgeMass ed x
  change (∑ e, ∑ f, meetingTerm ed x e f) - ∑ e,y e =
    ∑ e, y e*((∑ f∈closedNeighbors ed e, y f)-1)
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum,closedNeighbors,blockers,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  by_cases H : Disjoint (ed e) (ed f)
  · have H' : ¬ (ed e ∩ ed f).Nonempty := fun hn => (Finset.not_disjoint_iff_nonempty_inter.mpr hn) H
    simp [H,H',meetingTerm]
  · have H' := Finset.not_disjoint_iff_nonempty_inter.mp H
    simp [H,H',meetingTerm,y]

theorem average_partition_account_support {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (card fee resid : Ω → ℝ) (α E0 mass : ℝ)
    (hw : ∀ o, 0 ≤ w o) (hwn : (∑ o, w o) = 1)
    (ha : α ≤ 1) (hmass : 0 ≤ mass) (hcard : (∑ o, w o * card o) = α*mass)
    (h : ∀ o, 0 < w o → E0 ≤ (card o-mass)/3 + fee o/α + resid o) :
    E0 ≤ (∑ o, w o*fee o)/α + ∑ o, w o*resid o := by
  have hp (o : Ω) :
      w o*E0 ≤ w o*((card o-mass)/3+fee o/α+resid o) := by
    by_cases H : w o = 0
    · simp [H]
    · exact mul_le_mul_of_nonneg_left (h o (lt_of_le_of_ne (hw o) (Ne.symm H))) (hw o)
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun o _ => hp o)
  simp only [mul_add,Finset.sum_add_distrib,← mul_div_assoc, ← Finset.sum_div] at H
  have Hbase : (∑ o, w o * (card o - mass)) = α * mass - mass := by
    simp [mul_sub,Finset.sum_sub_distrib,hcard, ← Finset.sum_mul,hwn]
  rw [← Finset.sum_mul,hwn,one_mul,Hbase] at H
  have hn : α * mass - mass ≤ 0 := by
    simpa using sub_nonpos.mpr (mul_le_mul_of_nonneg_right ha hmass)
  linarith only [H,hn]

def independentMean (p : Finset E → ℝ) (f : Finset E → Finset E → ℝ) : ℝ :=
  ∑ s : Finset E, ∑ t : Finset E, p s*p t*f s t

theorem independentMean_swap (p : Finset E → ℝ) (f : Finset E → Finset E → ℝ) :
    independentMean p (fun t s => f s t) = independentMean p f := by
  unfold independentMean
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_comm (p t) (p s)]

theorem independentMean_iterated (p : Finset E → ℝ) (f : Finset E → Finset E → ℝ) :
    independentMean p f = ∑ s, p s*(∑ t, p t*f s t) := by
  unfold independentMean
  simp [Finset.mul_sum,mul_assoc]

/-- The final unconditional bridge, given the one-sided actual partition
average and the checked conditional component bound averaged over ties.
Matching-law support and exact cardinal expectation are not assumptions
beyond the original CriticalDistribution. -/
theorem critical_compare_from_conditional (ed : E → Finset V) (d : CriticalDistribution ed)
    (fee residual : Finset E → Finset E → ℝ)
    (hres : ∀ s t, 0 ≤ residual s t)
    (hside : ∀ s, 0 < d.law s → budgetSurplus ed d.x ≤
      ((s.card:ℝ)-∑ e, edgeMass ed d.x e)/3 +
      (∑ t, d.law t * fee s t)/d.t + ∑ t, d.law t*residual s t)
    (hcmp : ∀ s t, 0 < d.law s → 0 < d.law t →
      fee s t + fee t s + residual s t + residual t s ≤ netLinkBudget ed s t) :
    2*d.t*closedSurplus ed (discountMap ed d.x) ≤
      ∑ s : Finset E, ∑ t : Finset E, d.law s*d.law t*netLinkBudget ed s t := by
  let p := d.law
  let α := d.t
  let mass := ∑ e, edgeMass ed d.x e
  have hnorm : (∑ s, p s) = 1 := d.law_valid.2.1
  have hp : ∀ s, 0 ≤ p s := d.law_valid.1
  have hm : 0 ≤ mass := Finset.sum_nonneg (fun e _ =>
    mul_nonneg (div_nonneg zero_le_one (rankFactor_pos (by have H := d.no_singleton e; omega)).le)
      (d.fractional_pos e).le)
  have hcard : (∑ s, p s*(s.card:ℝ)) = α*mass := by
    rw [expected_card]
    simp_rw [show ∀ e, marginal p e = α*edgeMass ed d.x e from d.marginals_exact]
    rw [← Finset.mul_sum]
  have h := average_partition_account_support p (fun s => (s.card:ℝ))
    (fun s => ∑ t, p t*fee s t) (fun s => ∑ t, p t*residual s t)
    α (budgetSurplus ed d.x) mass hp hnorm d.t_lt_one.le hm hcard hside
  simp_rw [← independentMean_iterated] at h
  have hR : 0 ≤ independentMean p residual := by
    unfold independentMean
    exact Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun t _ =>
      mul_nonneg (mul_nonneg (hp s) (hp t)) (hres s t)))
  have hT : independentMean p (fun s t => fee s t + fee t s + residual s t + residual t s) ≤
      independentMean p (netLinkBudget ed) := by
    unfold independentMean
    apply Finset.sum_le_sum
    intro s _
    apply Finset.sum_le_sum
    intro t _
    by_cases Hs : p s = 0
    · simp [Hs]
    by_cases Ht : p t = 0
    · simp [Ht]
    exact mul_le_mul_of_nonneg_left (hcmp s t (lt_of_le_of_ne (hp s) (Ne.symm Hs))
      (lt_of_le_of_ne (hp t) (Ne.symm Ht))) (mul_nonneg (hp s) (hp t))
  have hsplit :
      independentMean p (fun s t => fee s t + fee t s + residual s t + residual t s) =
      independentMean p fee + independentMean p fee + independentMean p residual + independentMean p residual := by
    have H : independentMean p (fun s t => fee s t + fee t s + residual s t + residual t s) =
        independentMean p fee + independentMean p (fun s t => fee t s) +
          independentMean p residual + independentMean p (fun s t => residual t s) := by
      simp only [independentMean,mul_add,Finset.sum_add_distrib]
    rw [H,independentMean_swap p fee,independentMean_swap p residual]
  rw [hsplit] at hT
  rw [← budgetSurplus_eq_closed]
  exact two_way_partition_comparison α (budgetSurplus ed d.x) _ _ _ _
    (independentMean p (netLinkBudget ed)) d.t_pos d.t_lt_one.le hR hR h h hT

#print axioms budgetSurplus_eq_closed
#print axioms critical_compare_from_conditional
end
end FKS
