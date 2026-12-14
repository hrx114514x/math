import Suite.MatroidV10SparsePressureAccounting
open scoped BigOperators
namespace MatroidBounds
section

/-- Multiple-blocked labels can spend at most twice their excess incidences. -/
theorem sparse_multiple_blocker_total {E : Type} (U : Finset E)
    (count : E → ℕ) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e) :
    (∑ e ∈ U, (if 2 ≤ count e then (count e : ℝ) * x e else 0)) ≤
    2 * ∑ e ∈ U, (count e - 1 : ℕ) * x e := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  by_cases h : 2 ≤ count e
  · rw [if_pos h, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hx e)
    have hn : count e ≤ 2 * (count e - 1) := by omega
    exact_mod_cast hn
  · rw [if_neg h]
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (hx e))

/-- Terminal deterministic §5 ledger: once each ordinary capacity is
charged to the indicated categories, both inequalities in (6) follow. -/
theorem sparse_private_incidence_ledger
    (h n pricey rho slack loss transfer : ℝ)
    (hh : 0 < h) (hr : 0 ≤ rho) (hs : 0 ≤ slack) (hl : 0 ≤ loss)
    (ht : 0 ≤ transfer)
    (hPricey : pricey ≤ 2*rho + loss + transfer)
    (hCount : 4*h*n ≤ slack + 4*rho + transfer + loss) :
    pricey ≤ 2*(rho+slack+loss+transfer) ∧
      n ≤ (rho+slack+loss+transfer)/h := by
  constructor
  · linarith
  · apply (le_div_iff₀ hh).mpr
    nlinarith only [hCount,hs,hl,ht]

#print axioms sparse_multiple_blocker_total
#print axioms sparse_private_incidence_ledger
end
end MatroidBounds
