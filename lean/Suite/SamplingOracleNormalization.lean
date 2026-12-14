import Suite.SamplingProgress

/-! Transfer the gain in the search oracle on the temporarily thinned
marginals back to a valid gain in the actual update. Existence of the oracle
move is a hypothesis, not an asserted property of the FKS search. -/

namespace LeanSuite.SamplingProgress
open scoped BigOperators
variable {E : Type*} [Fintype E]

theorem clipped_price_gain (y v a : E → ℝ) {g D n lam : ℝ}
    (hg : 0 ≤ g) (hD : 0 < D) (hdom : ∀ e, deficit y v g e ≤ D)
    (hn : (Fintype.card E : ℝ) ≤ n) (hbudget : n*g ≤ lam/2)
    (horacle : lam < ∑ e, (deficit y v g e / D) * (a e - min (y e) (v e))) :
    (lam/2)*D ≤ ∑ e, deficit y v g e * (a e - v e) := by
  let h (e : E) := deficit y v g e / D
  let z (e : E) := min (y e) (v e)
  have hn₀ (e : E) : 0 ≤ h e := div_nonneg (le_max_right _ _) hD.le
  have hn₁ (e : E) : h e ≤ 1 := (div_le_iff₀ hD).mpr (by simpa using hdom e)
  have hcoord (e : E) : h e * (v e-z e) ≤ g := by
    by_cases hzero : deficit y v g e = 0
    · simp [h,hzero,hg]
    by_cases hy : y e ≤ v e
    · have hd : 0 < deficit y v g e := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hzero)
      have hraw : 0 < y e+g-v e := by
        unfold deficit at hd
        exact (lt_max_iff.mp hd).resolve_right (lt_irrefl _)
      simp only [z, min_eq_left hy]
      have hdiff := sub_nonneg.mpr hy
      calc
        _ ≤ 1 * (v e-y e) := mul_le_mul_of_nonneg_right (hn₁ e) hdiff
        _ ≤ _ := by linarith
    · simp only [z, min_eq_right (le_of_not_ge hy), sub_self, mul_zero]
      exact hg
  have hsum : ∑ e, h e*(v e-z e) ≤ n*g := by
    calc
      _ ≤ ∑ _ : E, g := Finset.sum_le_sum (fun e _ => hcoord e)
      _ = (Fintype.card E : ℝ)*g := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hn hg
  have heq : ∑ e, h e*(a e-z e) =
      (∑ e, h e*(a e-v e)) + ∑ e, h e*(v e-z e) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => by ring)
  change lam < ∑ e, h e*(a e-z e) at horacle
  have hnet : lam/2 ≤ ∑ e, h e*(a e-v e) := by
    rw [heq] at horacle
    linarith only [hbudget,hsum,horacle]
  have hscaled := mul_le_mul_of_nonneg_right hnet hD.le
  rw [Finset.sum_mul] at hscaled
  convert hscaled using 1
  apply Finset.sum_congr rfl
  intro e _
  dsimp [h]
  field_simp [hD.ne']

#print axioms clipped_price_gain
end LeanSuite.SamplingProgress
