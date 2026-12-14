import Suite.FKSRetainBudgetAccounting
import Suite.FKSRetainBudgetGeometry

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {V E Ω : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [Fintype Ω]
variable {ed : E → Finset V} {h : E → ℝ} {s : Finset E}

def BlockerAssignment.retainedOrdinary (a : BlockerAssignment ed h s)
    (c : E → Option V) (e : E) : ℝ :=
  open Classical in if a.retained c e then 0 else 1/3 + linearSurcharge ed e

def BlockerAssignment.retainedDeficit (a : BlockerAssignment ed h s)
    (c : E → Option V) (x : E → ℝ) (f : E) : ℝ :=
  orderedPartCost ed x (a.partLabel c) (Sum.inl f) -
    (1 - cliqueMass (a.partLabel c) (edgeMass ed x) (Sum.inl f))/3

/-- Section 6 accounting for one actually retained partition: all its
external rank and intersection credits are paid from the same partition
budget, and the additive ordinary fee is transferred to the independent
second draw using the true matching marginals. -/
theorem BlockerAssignment.one_partition_expected_account
    (a : BlockerAssignment ed h s) (c : E → Option V) (x : E → ℝ)
    (p : Finset E → ℝ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ 1)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (hp : ∀ t, 0 ≤ p t)
    (hz : ∀ e, marginal p e = α*edgeMass ed x e)
    (D : RetainedCreditData ed (a.partLabel c)) (resid : Finset E → ℝ)
    (hres :
      ∑ f ∈ s, a.retainedDeficit c x f ≤
        ∑ t, p t * ((∑ e, ∑ f, (creditRank ed (edgeMass ed x) D.rankEvent t e f +
            creditIntersection (edgeMass ed x) D.intersectionEvent t e f)) + resid t)) :
    budgetSurplus ed x ≤ ((s.card : ℝ) - ∑ e, edgeMass ed x e)/3 +
      (∑ t, p t * (∑ e ∈ t, a.retainedOrdinary c e))/α + ∑ t, p t * resid t := by
  let label := a.partLabel c
  let y := edgeMass ed x
  let C (t : Finset E) := ∑ e, ∑ f, (creditRank ed y D.rankEvent t e f +
    creditIntersection y D.intersectionEvent t e f)
  have hmin (e : E) : 1 ≤ (ed e).card := Finset.card_pos.mpr (he e)
  have hy (e : E) : 0 ≤ y e := mul_nonneg
    (div_nonneg zero_le_one (rankFactor_pos (hmin e)).le) (hx.1 e)
  have hbd := partition_budget label ed x he hx
  have hbase := a.partition_baseline c x he
  change internalCost label ed x ≤ ((s.card:ℝ) - ∑ e, y e)/3 +
    (∑ e, y e * a.retainedOrdinary c e) + ∑ f ∈ s, a.retainedDeficit c x f at hbase
  have hcredit : (∑ t, p t * C t) ≤ externalCost label ed x :=
    retained_cluster_credits_paid D (a.retained_partition c he hh hs) x p hmin hx.1 hp (fun e =>
      (hz e).le.trans (by
        calc
          α * edgeMass ed x e ≤ 1 * edgeMass ed x e := mul_le_mul_of_nonneg_right ha' (hy e)
          _ = _ := one_mul _))
  change ∑ f ∈ s, a.retainedDeficit c x f ≤ ∑ t, p t * (C t + resid t) at hres
  simp only [mul_add,Finset.sum_add_distrib] at hres
  have hfee : (∑ t, p t * (∑ e ∈ t, a.retainedOrdinary c e))/α =
      ∑ e, y e * a.retainedOrdinary c e := by
    rw [expected_additive_statistic]
    simp_rw [hz, mul_assoc]
    rw [← Finset.mul_sum]
    rw [mul_div_cancel_left₀ _ ha.ne']
  rw [hfee]
  linarith only [hbd,hbase,hcredit,hres]

/-- Average the pointwise one-partition account. This identification does
not assume independence of activation and the cover; only the actual
first matching count and second-draw marginals enter before this step. -/
theorem average_partition_account (w : Ω → ℝ) (card fee resid : Ω → ℝ)
    (α E0 mass : ℝ) (hw : ∀ o, 0 ≤ w o) (hwn : (∑ o, w o) = 1)
    (ha : α ≤ 1) (hmass : 0 ≤ mass) (hcard : (∑ o, w o * card o) = α*mass)
    (h : ∀ o, E0 ≤ (card o-mass)/3 + fee o/α + resid o) :
    E0 ≤ (∑ o, w o*fee o)/α + ∑ o, w o*resid o := by
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset Ω))
    (fun o _ => mul_le_mul_of_nonneg_left (h o) (hw o))
  simp only [mul_add, Finset.sum_add_distrib, mul_div_assoc, ← Finset.sum_div] at H
  have Hbase : (∑ o, w o * (card o - mass)) = α * mass - mass := by
    simp [mul_sub,Finset.sum_sub_distrib,hcard, ← Finset.sum_mul,hwn]
  simp only [← mul_div_assoc, ← Finset.sum_div] at H
  rw [← Finset.sum_mul,hwn,one_mul,Hbase] at H
  have hn : α * mass - mass ≤ 0 := by
    simpa using sub_nonpos.mpr (mul_le_mul_of_nonneg_right ha hmass)
  linarith only [H,hn]

/-- The final symmetrization accounting: nonnegative residuals can be
unscaled once α<1, and the expected component inequality then suffices.
The component inequality itself is not proved here. -/
theorem two_way_partition_comparison (α E0 fee₁ fee₂ res₁ res₂ L : ℝ)
    (ha : 0 < α) (ha' : α ≤ 1)
    (hr₁ : 0 ≤ res₁) (hr₂ : 0 ≤ res₂)
    (h₁ : E0 ≤ fee₁/α+res₁) (h₂ : E0 ≤ fee₂/α+res₂)
    (hcmp : fee₁+fee₂+res₁+res₂ ≤ L) : 2*α*E0 ≤ L := by
  have up₁ := mul_le_mul_of_nonneg_left h₁ ha.le
  have up₂ := mul_le_mul_of_nonneg_left h₂ ha.le
  rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ ha.ne'] at up₁ up₂
  have hm₁ : α*res₁ ≤ res₁ := by simpa using mul_le_mul_of_nonneg_right ha' hr₁
  have hm₂ : α*res₂ ≤ res₂ := by simpa using mul_le_mul_of_nonneg_right ha' hr₂
  nlinarith only [up₁,up₂,hm₁,hm₂,hcmp]

#print axioms BlockerAssignment.one_partition_expected_account
#print axioms average_partition_account
#print axioms two_way_partition_comparison
end
end FKS
