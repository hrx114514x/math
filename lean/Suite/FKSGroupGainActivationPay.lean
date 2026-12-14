import Suite.FKSGroupGainActivationCost

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E] [Fintype E]

/-- Pay the fixed deterministic excess with true activation a posteriori.
The payment may depend arbitrarily on the sampled matching; the precise
elasticity term pays only the loss in activation mass. -/
theorem gain_activated_deficit_paid (p : Finset E→ℝ) (active : Finset E→Prop)
    [DecidablePred active] (pay : Finset E→ℝ) (G p₀ : ℝ) (h₀ : 0<p₀)
    (hp : ∀ s,0≤p s) (hPay : ∀ s,0<p s→active s→0≤pay s)
    (hPoint : ∀ s,0<p s→active s→G≤p₀*pay s) :
    G≤(∑ s,p s*(if active s then pay s else 0))+
      (max G 0/p₀)*max (p₀-(∑ s,if active s then p s else 0)) 0 := by
  classical
  let P := ∑ s,if active s then p s else 0
  let k := max G 0/p₀
  have hk : 0≤k := div_nonneg (le_max_right _ _) h₀.le
  have hK : G≤k*p₀ := by
    dsimp only [k]
    rw [div_mul_cancel₀ _ h₀.ne']
    exact le_max_left _ _
  have hE : k*P≤∑ s,p s*(if active s then pay s else 0) := by
    unfold P
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    by_cases ha : active s
    · simp only [if_pos ha]
      by_cases hs : p s=0
      · simp [hs]
      have hpos := lt_of_le_of_ne (hp s) (Ne.symm hs)
      have hK' : k≤pay s := (div_le_iff₀ h₀).mpr (max_le
        (by simpa only [mul_comm] using hPoint s hpos ha)
        (mul_nonneg (hPay s hpos ha) h₀.le))
      rw [mul_comm k]
      exact mul_le_mul_of_nonneg_left hK' (hp s)
    · simp [ha]
  have hErr := mul_le_mul_of_nonneg_left (le_max_left (p₀-P) 0) hk
  change G≤_+k*max (p₀-P) 0
  nlinarith only [hK,hE,hErr]

#print axioms gain_activated_deficit_paid
end
end FKS
