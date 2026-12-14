import Suite.FKSGroupGainAdaptiveFeeFlat
import Suite.FKSGroupGainDeletionFee
import Suite.FKSGroupGainProjectedLeaf

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {V E C : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq C] [Fintype C]

/-- Actual sum of costs of momentarily removed high clients, with
activation dependence allowed. On exceptional outcomes no removal fee
is assessed (the separate quote of one is used there). -/
theorem gain_projected_adaptive_removal_expected
    (ed : E→Finset V) (H : Finset E) (h w : E→ℝ) (p : Finset E→ℝ)
    (label : {e : E // e∈H}→C)
    (B : RetainedStarCatalogue (fun e : {e : E // e∈H} => ed e.1) label)
    (bad : Finset (Finset E)) (σ τ : ℝ) (hp : ∀ t,0≤p t)
    (hσ : 0<σ) (hτ : 0<τ) (hh : ∀ e,0≤h e)
    (hw : ∀ e∈H,0≤w e ∧ w e≤marginal p e) :
    let keep (t : Finset E) (e : {e : E // e∈H}) := gainLowCost ed h H t e.1≤σ*τ
    (∑ t,p t*(if t∉bad then ∑ j : {c : C // c∈B.stars},
      if B.creditData.active (gainHighProject H t) j.1 then
        26*(∑ e∈B.gainStarDrop j (keep t),w e.1.1) else 0 else 0))≤
      (26/σ)*gainExpectedLowPair ed h H τ p := by
  classical
  dsimp only
  have HT := gain_deletion_fee_control ed H h w p σ τ 26 hσ hτ
    (by norm_num) hp hh (fun e he => (hw e he).2)
  apply le_trans _ HT
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (hp t)
  by_cases hb : t∉bad
  · rw [if_pos hb]
    have HH := B.gain_adaptive_removal_fee_flat
      (fun e : {e : E // e∈H} => gainLowCost ed h H t e.1≤σ*τ)
      (B.creditData.active (gainHighProject H t)) (fun e => w e.1) (fun e => (hw e.1 e.2).1)
    have HE : (∑ e : {e : E // e∈H},if σ*τ<gainLowCost ed h H t e.1 then 26*w e.1 else 0) =
        ∑ e∈H,if σ*τ<gainLowCost ed h H t e then 26*w e else 0 :=
      (Finset.sum_subtype H (p := fun e : E => e∈H) (fun _ => Iff.rfl)
        (fun e => if σ*τ<gainLowCost ed h H t e then 26*w e else 0)).symm
    rw [← HE]
    apply le_trans _ (HH.trans_eq _)
    · exact Finset.sum_le_sum (fun j _ => by
        split
        · rw [Finset.mul_sum]
        · exact le_rfl)
    · apply Finset.sum_congr rfl
      intro e _
      exact if_congr not_le rfl rfl
  · rw [if_neg hb]
    apply Finset.sum_nonneg
    intro e he
    split
    · exact mul_nonneg (by norm_num) (hw e he).1
    · exact le_rfl

#print axioms gain_projected_adaptive_removal_expected
end
end FKS
