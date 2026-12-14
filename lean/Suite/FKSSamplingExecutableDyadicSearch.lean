import Suite.FKSSamplingDyadicBitCap

namespace FKS
set_option maxHeartbeats 1800000

/-- The deterministic line search performs at most the supplied number
of halvings using rational comparisons. For b<1, compare the next
power of one half by doubling the rational threshold. -/
def samplingHalvings (b : ℚ) : ℕ→ℕ
  | 0 => 0
  | B+1 => if 1≤b then 0 else samplingHalvings (2*b) B+1

theorem sampling_halvings_accepted (b : ℚ) (B : ℕ) (hb : b≤2)
    (hB : (1/2:ℚ)^B≤b) :
    samplingHalvings b B≤B ∧ b/2≤(1/2:ℚ)^(samplingHalvings b B) ∧
      (1/2:ℚ)^(samplingHalvings b B)≤b := by
  induction B generalizing b with
  | zero =>
    simp only [samplingHalvings,pow_zero] at hB ⊢
    exact ⟨le_rfl,by linarith only [hb],hB⟩
  | succ B ih =>
    by_cases hOne : 1≤b
    · rw [samplingHalvings,if_pos hOne,pow_zero]
      exact ⟨Nat.zero_le _,by linarith only [hb],hOne⟩
    · have H : (1/2:ℚ)^B≤2*b := by
        rw [pow_succ] at hB
        linarith only [hB]
      obtain ⟨hA,hL,hU⟩ := ih (2*b) (by linarith only [lt_of_not_ge hOne]) H
      rw [samplingHalvings,if_neg hOne]
      refine ⟨Nat.succ_le_succ hA,?_,?_⟩
      · rw [pow_succ]
        linarith only [hL]
      · rw [pow_succ]
        linarith only [hU]

#print axioms sampling_halvings_accepted
end FKS
