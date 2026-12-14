import Suite.FKSGroupGainOneSide
import Suite.FKSGroupGainDeletionFee

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem gain_ordinary_robust_le_two_thirds (ed : E→Finset V)
    (R : E→Prop) [DecidablePred R] (e : E) (he : 2≤(ed e).card) :
    gainRobustOrdinary ed R e≤2/3 := by
  unfold gainRobustOrdinary
  split
  · norm_num
  · unfold linearSurcharge
    rw [star_card_surcharge ((by decide : 1≤2).trans he)]
    have HR : (2:ℝ)≤((ed e).card:ℝ) := by exact_mod_cast he
    have H := star_surcharge_anti (show (2:ℝ)≤2 by norm_num) HR
    norm_num [starSurcharge] at H ⊢
    linarith only [H]

/-- The ordinary fees attributable to clients discarded before the
partition are charged only to actual low interference. -/
theorem gain_discarded_ordinary_fee_control
    (ed : E→Finset V) (H : Finset E) (h : E→ℝ) (p : Finset E→ℝ)
    (R : Finset E→E→Prop) (σ τ : ℝ) (hσ : 0<σ) (hτ : 0<τ)
    (hp : ∀ s,0≤p s) (hh : ∀ e,0≤h e) (hr : ∀ e∈H,2≤(ed e).card) :
    (∑ s,p s*(∑ e∈H,if σ*τ<gainLowCost ed h H s e then
        gainRobustOrdinary ed (R s) e*marginal p e else 0))≤
      ((2/3)/σ)*gainExpectedLowPair ed h H τ p := by
  have HT := gain_deletion_fee_control ed H h (marginal p) p σ τ (2/3) hσ hτ
    (by norm_num) hp hh (fun _ _ => le_rfl)
  apply le_trans _ HT
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (hp s)
  apply Finset.sum_le_sum
  intro e he
  by_cases he' : σ*τ<gainLowCost ed h H s e
  · rw [if_pos he',if_pos he']
    have hz : 0≤marginal p e := by
      unfold marginal
      exact Finset.sum_nonneg fun t _ => by split <;> simp [hp]
    exact mul_le_mul_of_nonneg_right (gain_ordinary_robust_le_two_thirds ed (R s) e (hr e he)) hz
  · rw [if_neg he',if_neg he']

#print axioms gain_discarded_ordinary_fee_control
end
end FKS
