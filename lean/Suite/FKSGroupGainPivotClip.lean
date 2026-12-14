import Suite.FKSGroupGainBlockerMoment

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Actual mean of the pivot baseline when the first draw has marginal z
but the partition estimates are applied at clipped w. -/
theorem gain_clipped_pivot_base_exact (ed : E→Finset V) (H : Finset E)
    (p : Finset E→ℝ) (hp : Law ed p) (w : E→ℝ) :
    (∑ s,p s*(((s∩H).card:ℝ)-(∑ e∈H,w e))/3)=
      (∑ e∈H,(marginal p e-w e))/3 := by
  classical
  have Hsel := gain_sum_marginal_selected H p (fun _ => (1:ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul,mul_one] at Hsel
  simp_rw [mul_sub, sub_div]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Hsel,
    ← Finset.sum_mul, hp.2.1, one_mul, ← sub_div, ← Finset.sum_sub_distrib]

theorem gain_clipped_pivot_base_le (ed : E→Finset V) (H : Finset E)
    (p : Finset E→ℝ) (hp : Law ed p) (w : E→ℝ)
    (hW : ∀ e∈H,w e≤marginal p e) :
    (∑ s,p s*(((s∩H).card:ℝ)-(∑ e∈H,w e))/3)≤
      gainClipD ed H (marginal p) w/3 := by
  rw [gain_clipped_pivot_base_exact ed H p hp w]
  apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<3)).mpr
  unfold gainClipD
  apply Finset.sum_le_sum
  intro e he
  have hz (f : E) (_ : f∈H) : 0≤marginal p f := by
    unfold marginal
    exact Finset.sum_nonneg (fun s _ => by split <;> simp [hp.1])
  have HL := gainBlockerLoad_nonneg ed H (marginal p) hz e
  exact le_mul_of_one_le_right (sub_nonneg.mpr (hW e he)) (by linarith only [HL])

#print axioms gain_clipped_pivot_base_exact
#print axioms gain_clipped_pivot_base_le
end
end FKS
