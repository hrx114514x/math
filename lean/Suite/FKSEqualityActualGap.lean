import Suite.FKSEqualityExpectedGap
import Suite.FKSRetainBudgetCriticalAccount

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {ed : E → Finset V} {h : E → ℝ} {s : Finset E}

theorem BlockerAssignment.actual_partition_gap
    (a : BlockerAssignment ed h s) (c : E → Option V) (x : E → ℝ) (v₀ : V)
    (p : Finset E → ℝ) (α : ℝ) (ha : 0 < α) (ha' : α ≤ 1)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) (hh : ∀ e, 0 < h e)
    (hs : MaximalWeight ed h s) (hmin : ∀ e, 2 ≤ (ed e).card)
    (hinj : Function.Injective ed) (hp : ∀ t, 0 ≤ p t) (hpm : (∑ t, p t) = 1)
    (hz : ∀ e, marginal p e = α*edgeMass ed x e)
    (hm : ∀ t, 0 < p t → MaximalWeight ed h t)
    (cover : Finset E → E → E)
    (hc : ∀ t, 0 < p t → ∀ e,
      let B := a.starCatalogue c x v₀ hh hs he hx hmin hinj
      B.isLeaf e → B.creditData.active t (a.partLabel c e) →
        cover t e ∈ t ∧ B.leaf e ∈ ed (cover t e)) :
    let B := a.starCatalogue c x v₀ hh hs he hx hmin hinj
    let rank t e := (ed (cover t e)).card
    budgetSurplus ed x + a.partitionGap c x ≤ ((s.card : ℝ) - ∑ e, edgeMass ed x e)/3 +
      (∑ t, p t * (∑ e ∈ t, a.retainedOrdinary c e))/α +
      ∑ t, p t * B.totalResidual rank t := by
  classical
  dsimp only
  let B := a.starCatalogue c x v₀ hh hs he hx hmin hinj
  let rank (t : Finset E) (e : E) := (ed (cover t e)).card
  have hy (e : E) : 0 ≤ edgeMass ed x e :=
    mul_nonneg (div_nonneg zero_le_one (rankFactor_pos (by have H := hmin e; omega)).le) (hx.1 e)
  have hzm (e : E) : marginal p e ≤ edgeMass ed x e := by
    rw [hz e]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha' (hy e)
  have H := B.expected_all_pay x p cover hx (a.retained_partition c he hh hs)
    hmin hp hpm hzm (fun t ht => (hm t ht).1) hc
  have HF := a.sum_catalogue_deficits c x v₀ hh hs he hx hmin hinj
  exact a.one_partition_expected_gap c x p α ha ha' he hx hh hs hp hz
    B.creditData (B.totalResidual rank) (HF.trans H)

#print axioms BlockerAssignment.actual_partition_gap
end
end FKS
