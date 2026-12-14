import Suite.FKSRetainBudget

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
variable {V E C : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [DecidableEq C]
attribute [local instance] Classical.propDecidable

/-- Grouping the credits by the uniquely oriented pair, with different
events for the two terms. The left (rank) event additionally uses f in T,
the right (intersection) event additionally uses e in T. -/
def creditRank (ed : E → Finset V) (y : E → ℝ)
    (r : Finset E → E → E → Prop) (t : Finset E) (e f : E) : ℝ :=
  if r t e f ∧ f ∈ t then rankCredit (ed f).card * y e else 0

def creditIntersection (y : E → ℝ)
    (d : Finset E → E → E → Prop) (t : Finset E) (e f : E) : ℝ :=
  if d t e f ∧ e ∈ t then 2 * y f else 0

theorem external_budget_pays_both_credits
    (ed : E → Finset V) (x : E → ℝ) (label : E → C) (p : Finset E → ℝ)
    (r d : Finset E → E → E → Prop)
    (hmin : ∀ e, 1 ≤ (ed e).card) (hx : ∀ e, 0 ≤ x e)
    (hp : ∀ t, 0 ≤ p t) (hz : ∀ e, marginal p e ≤ edgeMass ed x e)
    (hr : ∀ t e f, r t e f → mixedExternalBudget ed label e f)
    (hd : ∀ t e f, d t e f → mixedExternalBudget ed label e f ∧ 2 ≤ overlap ed e f) :
    let y := edgeMass ed x
    (∑ t, p t * (∑ e, ∑ f, (creditRank ed y r t e f + creditIntersection y d t e f)))
      ≤ externalCost label ed x := by
  dsimp only
  let y := edgeMass ed x
  have hy (e : E) : 0 ≤ y e :=
    mul_nonneg (div_nonneg zero_le_one (rankFactor_pos (hmin e)).le) (hx e)
  let R t e f := creditRank ed y r t e f
  let D t e f := creditIntersection y d t e f
  have pair (e f : E) :
      (∑ t, p t * (R t e f + D t e f)) ≤ spentMixedPair ed x label e f := by
    rw [show (∑ t, p t * (R t e f + D t e f)) =
        (∑ t, p t * R t e f) + ∑ t, p t * D t e f by
      simp only [mul_add, Finset.sum_add_distrib]]
    by_cases H : mixedExternalBudget ed label e f
    · have Hrank0 := credit_on_event_le_marginal p (fun t => r t e f) f
        (rankCredit (ed f).card * y e) hp (mul_nonneg (rankCredit_nonneg (hmin f)) (hy e))
      have Hrank : (∑ t, p t * R t e f) ≤ rankExcess (ed e).card (ed f).card * (y e*y f) := by
        calc
          _ ≤ (rankCredit (ed f).card * y e) * marginal p f := by
            simpa only [R, creditRank, mul_ite, mul_zero] using Hrank0
          _ ≤ (rankCredit (ed f).card * y e) * y f :=
            mul_le_mul_of_nonneg_left (hz f) (mul_nonneg (rankCredit_nonneg (hmin f)) (hy e))
          _ ≤ _ := by
            rw [mul_assoc, H.1]
            exact mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg (hy e) (hy f))
      have Hinter : (∑ t, p t * D t e f) ≤ (if 2 ≤ overlap ed e f then 2 else 0) * (y e*y f) := by
        by_cases K : 2 ≤ overlap ed e f
        · rw [if_pos K]
          have HH := credit_on_event_le_marginal p (fun t => d t e f) e (2 * y f) hp (mul_nonneg (by norm_num) (hy f))
          calc
            _ ≤ (2*y f) * marginal p e := by
              simpa only [D, creditIntersection, mul_ite, mul_zero] using HH
            _ ≤ (2*y f)*y e := mul_le_mul_of_nonneg_left (hz e) (mul_nonneg (by norm_num) (hy f))
            _ = _ := by ring
        · rw [if_neg K,zero_mul]
          apply le_of_eq
          apply Finset.sum_eq_zero
          intro t _
          have Hn : ¬ d t e f := fun ht => K (hd t e f ht).2
          simp [D,creditIntersection,Hn]
      change _ ≤ (if mixedExternalBudget ed label e f then
        (rankExcess (ed e).card (ed f).card + (if 2 ≤ overlap ed e f then 2 else 0)) *
        (y e*y f) else 0)
      rw [if_pos H,add_mul]
      exact add_le_add Hrank Hinter
    · rw [spentMixedPair,if_neg H]
      have Hr (t : Finset E) : ¬ r t e f := fun ht => H (hr t e f ht)
      have Hd (t : Finset E) : ¬ d t e f := fun ht => H (hd t e f ht).1
      simp [R,D,creditRank,creditIntersection,Hr,Hd]
  change (∑ t, p t*(∑ e, ∑ f, (R t e f + D t e f))) ≤ _
  calc
    _ = ∑ t : Finset E, ∑ e : E, ∑ f : E, p t*(R t e f + D t e f) := by
      apply Finset.sum_congr rfl
      intro t _
      calc
        _ = ∑ e : E, p t * (∑ f : E, (R t e f + D t e f)) :=
          Finset.mul_sum (Finset.univ : Finset E) (fun e => ∑ f : E, (R t e f + D t e f)) (p t)
        _ = _ := Finset.sum_congr rfl (fun e _ =>
          Finset.mul_sum (Finset.univ : Finset E) (fun f => R t e f + D t e f) (p t))
    _ = ∑ e : E, ∑ t : Finset E, ∑ f : E, p t*(R t e f + D t e f) := Finset.sum_comm
    _ = ∑ e : E, ∑ f : E, ∑ t : Finset E, p t*(R t e f + D t e f) := by
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ ≤ ∑ e, ∑ f, spentMixedPair ed x label e f :=
      Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun f _ => pair e f))
    _ ≤ _ := spent_mixed_pairs_le_external ed x label hmin hx

#print axioms external_budget_pays_both_credits
end
end FKS
