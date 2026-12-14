import Suite.FKSGroupGainGroupedReserved
import Suite.FKSRetainBudgetCenter
import Suite.FKSGroupGainLocalAdaptive

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V}

/-- If the second original matching is exceptional, quote exactly one
per activated original star, with no invented covering edge or rank. -/
theorem ActualStarPartition.gain_exceptional_reserved_pay
    (S : ActualStarPartition ed) (x : E→ℝ)
    (hx : Feasible ed x) (hcl : ∀ e f,(ed e∩ed f).Nonempty) :
    gainReservedExcess ed x≤(1/3-(∑ e∈S.avoid,edgeMass ed x e))*1 := by
  classical
  have H := S.gain_reserved_localResidual_pays x (fun _ => 2) false hx hcl
    (fun _ _ => le_rfl) (by simp)
  dsimp only at H
  simp only [rankCredit_values.1,zero_mul,Finset.sum_const_zero,Bool.false_eq_true,if_false,add_zero,zero_add] at H
  have HR : S.localResidual (fun _ => 2) false≤1 := by
    unfold ActualStarPartition.localResidual
    split
    · unfold fourChoice
      split <;> norm_num
    · refine (min_le_right _ _).trans ?_
      unfold clippedLeafResidual
      have hk : (4:ℝ)≤(max 4 (S.two.filter (fun _ => (2:ℕ)<5)).card:ℕ) := by
        exact_mod_cast (le_max_left 4 (S.two.filter (fun _ => (2:ℕ)<5)).card)
      apply (div_le_iff₀ (by linarith only [hk])).mpr
      linarith only [hk]
  have HP := S.avoiding_mass_le ed x hx hcl
  exact H.trans (mul_le_mul_of_nonneg_left HR (by linarith only [HP]))

#print axioms ActualStarPartition.gain_exceptional_reserved_pay
end
end FKS
