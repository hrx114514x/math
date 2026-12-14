import Suite.FKSGroupCapacitySlotProbability

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

theorem discount_nonsingleton_le_two_thirds (k : ℕ) (h : 2≤k) :
    discount k≤(2:ℝ)/3 := by
  have hk : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hr : (3:ℝ)/2≤rankFactor k := by
    rcases eq_or_lt_of_le h with rfl | H
    · norm_num [rankFactor]
    · have H' : (3:ℝ)≤k := by exact_mod_cast (show 3≤k by omega)
      have hp : 0≤(1:ℝ)/k := by positivity
      unfold rankFactor
      linarith only [H',hp]
  have q := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3/2) hr
  norm_num [discount] at q ⊢
  exact q

variable {U P : Type} [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P]

theorem probabilitySlotUsed_le_two_thirds_load
    (cloned : P→Finset U) (p : Finset P→ℝ) (hp : Law cloned p)
    (w : P→ℝ) (hw : ∀ e,0≤w e) (hr : ∀ e,2≤(cloned e).card)
    (hm : ∀ e,marginal p e=discount (cloned e).card*w e)
    (slot : U) (u : ℝ)
    (hload : (∑ e∈Finset.univ.filter (fun e => slot∈cloned e),w e)≤u) :
    probabilitySlotUsed cloned p slot≤2*u/3 := by
  rw [probabilitySlotUsed_eq_marginals cloned p hp slot]
  have H : (∑ e∈Finset.univ.filter (fun e => slot∈cloned e),marginal p e)≤
      ∑ e∈Finset.univ.filter (fun e => slot∈cloned e),(2/3:ℝ)*w e := by
    apply Finset.sum_le_sum
    intro e _
    rw [hm]
    exact mul_le_mul_of_nonneg_right (discount_nonsingleton_le_two_thirds _ (hr e)) (hw e)
  rw [← Finset.mul_sum] at H
  linarith only [H,hload]

#print axioms discount_nonsingleton_le_two_thirds
#print axioms probabilitySlotUsed_le_two_thirds_load
end
end FKS
