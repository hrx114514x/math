import Suite.FKSSamplingExecutableDyadicSearch
import Suite.FKSSamplingThinningDenominator

namespace FKS
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3400000

/-- Same bounded line-search recursion, logging threshold values and
charging at most one comparison and one doubling in each call. -/
def samplingHalvingsCharged (b : ℚ) : ℕ→(ℕ×ℕ×List ℚ)
  | 0 => (0,0,[b])
  | B+1 =>
    if 1≤b then (0,1,[b])
    else let P := samplingHalvingsCharged (2*b) B
         (P.1+1,P.2.1+2,b::P.2.2)

theorem sampling_halvings_charged_result (b : ℚ) (B : ℕ) :
    (samplingHalvingsCharged b B).1=samplingHalvings b B := by
  induction B generalizing b with
  | zero => rfl
  | succ B ih =>
    by_cases h : 1≤b <;> simp [samplingHalvingsCharged,samplingHalvings,h,ih]

theorem sampling_halvings_charged_budget (b : ℚ) (B : ℕ) :
    (samplingHalvingsCharged b B).2.1≤2*B := by
  induction B generalizing b with
  | zero => simp [samplingHalvingsCharged]
  | succ B ih =>
    by_cases h : 1≤b <;> simp only [samplingHalvingsCharged,h,if_true,if_false] <;>
      have H := ih (2*b) <;> omega

theorem sampling_halvings_charged_width (b : ℚ) (B : ℕ) (D : ℕ)
    (h : denominatorGrid D b) (hb : 0≤b∧b≤2) :
    ∀ q∈(samplingHalvingsCharged b B).2.2,denominatorGrid D q∧0≤q∧q≤2 := by
  induction B generalizing b with
  | zero =>
    intro q hq
    have H : q=b := by simpa [samplingHalvingsCharged] using hq
    exact H.symm ▸ ⟨h,hb⟩
  | succ B ih =>
    intro q hq
    by_cases H : 1≤b
    · have HE : q=b := by simpa [samplingHalvingsCharged,H] using hq
      exact HE.symm ▸ ⟨h,hb⟩
    · simp only [samplingHalvingsCharged,if_neg H,List.mem_cons] at hq
      rcases hq with rfl|hq
      · exact ⟨h,hb⟩
      · have hDouble : denominatorGrid D (2*b) := by
          rw [two_mul]
          exact denominatorGrid_add h h
        exact ih (2*b) hDouble ⟨mul_nonneg (by norm_num) hb.1,by linarith only [le_of_not_ge H]⟩ _ hq

#print axioms sampling_halvings_charged_result
#print axioms sampling_halvings_charged_width
end FKS
