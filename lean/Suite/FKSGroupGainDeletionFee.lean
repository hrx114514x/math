import Suite.FKSGroupGainSectionD

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- At the actual deletion threshold, the sum of all deleted client
masses is bounded by the manuscript's low-interference loss. No
independence of deletion/retention from the second draw is used. -/
theorem gain_deletion_fee_control
    (ed : E→Finset V) (H : Finset E) (h w : E→ℝ) (p : Finset E→ℝ)
    (σ τ κ : ℝ) (hσ : 0<σ) (hτ : 0<τ) (hκ : 0≤κ)
    (hp : ∀ s,0≤p s) (hh : ∀ e,0≤h e)
    (hw : ∀ e∈H,w e≤marginal p e) :
    (∑ t,p t*(∑ e∈H,if σ*τ<gainLowCost ed h H t e then κ*w e else 0)) ≤
      (κ/σ)*gainExpectedLowPair ed h H τ p := by
  classical
  let δ := σ*τ
  have hd : 0<δ := mul_pos hσ hτ
  let A (t : Finset E) (e : E) := gainLowCost ed h H t e/δ
  have Hpoint (t : Finset E) : (∑ e∈H,if δ<gainLowCost ed h H t e then κ*w e else 0) ≤
      κ*(∑ e∈H,marginal p e*A t e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    have hz : 0≤marginal p e := by
      unfold marginal
      exact Finset.sum_nonneg (fun s _ => by split <;> simp [hp])
    by_cases HB : δ<gainLowCost ed h H t e
    · rw [if_pos HB]
      have Ha : 1≤A t e := (le_div_iff₀ hd).mpr (by simpa using HB.le)
      exact mul_le_mul_of_nonneg_left ((hw e he).trans (le_mul_of_one_le_right hz Ha)) hκ
    · rw [if_neg HB]
      exact mul_nonneg hκ (mul_nonneg hz (div_nonneg (gainLowCost_nonneg ed h H t e hh) hd.le))
  have HT := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset E)))
    (fun t _ => mul_le_mul_of_nonneg_left (Hpoint t) (hp t))
  change _≤_ at HT
  apply HT.trans_eq
  have Hfac : (∑ t,p t*(κ*(∑ e∈H,marginal p e*A t e))) =
      κ*(∑ t,p t*(∑ e∈H,marginal p e*A t e)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [Hfac]
  simp_rw [← gain_sum_marginal_selected H p (A _)]
  change κ*gainExpectedLowPair ed h H (σ*τ) p=_
  rw [gainExpectedLowPair_rescale ed H h p σ τ]
  ring

#print axioms gain_deletion_fee_control
end
end FKS
