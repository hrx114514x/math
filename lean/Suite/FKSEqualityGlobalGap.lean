import Suite.FKSRetainBudgetGlobal

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- In the boundary case with exact unscaled marginals, any genuine
extra singleton saving must vanish everywhere on the first law's
support. This is the equality-case expectation argument, with no
assumptions on independence of activation and its charges. -/
theorem boundary_gap_zero (ed : E → Finset V) (x : E → ℝ)
    (p : Finset E → ℝ) (fee resid : Finset E → Finset E → ℝ) (gap : Finset E → ℝ)
    (hp : ∀ s, 0 ≤ p s) (hpn : (∑ s,p s)=1)
    (hy : ∀ e, marginal p e=edgeMass ed x e)
    (hg : ∀ s, 0 ≤ gap s)
    (hside : ∀ s, 0 < p s → budgetSurplus ed x + gap s ≤
      ((s.card:ℝ)-∑ e, edgeMass ed x e)/3 +
        (∑ t, p t*fee s t) + ∑ t, p t*resid s t)
    (hcomp : ∀ s t, 0 < p s → 0 < p t →
      fee s t+fee t s+resid s t+resid t s ≤ netLinkBudget ed s t)
    (s₀ : Finset E) (hs₀ : 0 < p s₀) :
    gap s₀ = 0 := by
  let E0 := budgetSurplus ed x
  let mass := ∑ e, edgeMass ed x e
  have hcard : (∑ s,p s*(s.card:ℝ))=mass := by
    simp [expected_card,hy,mass]
  have hbase : (∑ s,p s*((s.card:ℝ)-mass))=0 := by
    simp [mul_sub,Finset.sum_sub_distrib,hcard,← Finset.sum_mul,hpn]
  have hrow (s : Finset E) : p s*(E0+gap s) ≤ p s*((((s.card:ℝ)-mass)/3)+
      (∑ t,p t*fee s t) + ∑ t,p t*resid s t) := by
    by_cases hzero : p s=0
    · simp [hzero]
    · exact mul_le_mul_of_nonneg_left (hside s (lt_of_le_of_ne (hp s) (Ne.symm hzero))) (hp s)
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset E))) (fun s _ => hrow s)
  simp only [mul_add,Finset.sum_add_distrib,← mul_div_assoc,← Finset.sum_div,
    ← independentMean_iterated] at H
  rw [← Finset.sum_mul,hpn,one_mul,hbase,zero_div,zero_add] at H
  have Hcmp : independentMean p (fun s t => fee s t+fee t s+resid s t+resid t s) ≤
      independentMean p (netLinkBudget ed) := by
    unfold independentMean
    apply Finset.sum_le_sum
    intro s _
    apply Finset.sum_le_sum
    intro t _
    by_cases zs : p s=0
    · simp [zs]
    by_cases zt : p t=0
    · simp [zt]
    exact mul_le_mul_of_nonneg_left (hcomp s t (lt_of_le_of_ne (hp s) (Ne.symm zs))
      (lt_of_le_of_ne (hp t) (Ne.symm zt))) (mul_nonneg (hp s) (hp t))
  have Hsplit :
      independentMean p (fun s t => fee s t+fee t s+resid s t+resid t s) =
        independentMean p fee + independentMean p (fun s t => fee t s) +
          independentMean p resid + independentMean p (fun s t => resid t s) := by
    simp only [independentMean,mul_add,Finset.sum_add_distrib]
  have Hnet : independentMean p (netLinkBudget ed) = 2*E0 := by
    unfold independentMean
    rw [expected_pair_link_budget ed p hpn,show marginal p = discountMap ed x from funext hy]
    exact congrArg (fun z : ℝ => 2*z) (budgetSurplus_eq_closed ed x).symm
  rw [Hsplit,independentMean_swap p fee,independentMean_swap p resid,Hnet] at Hcmp
  have Hgap : (∑ s,p s*gap s) ≤ 0 := by linarith only [H,Hcmp]
  have HG := Finset.single_le_sum (s := (Finset.univ : Finset (Finset E)))
    (fun s _ => mul_nonneg (hp s) (hg s)) (Finset.mem_univ s₀)
  have H0 := HG.trans Hgap
  rw [mul_comm] at H0
  exact le_antisymm (nonpos_of_mul_nonpos_left H0 hs₀) (hg s₀)

#print axioms boundary_gap_zero
end
end FKS
