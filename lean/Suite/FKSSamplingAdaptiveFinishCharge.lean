import Suite.FKSSamplingAdaptiveRunCharge
import Suite.FKSSamplingAdaptiveGrid
import Suite.FKSSamplingAdaptiveFuelPolynomial

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 250000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

def samplingAdaptiveFinishCharged (y : E→ℚ) (R : SamplingAdaptiveRunCharge E) :
    SamplingAdaptiveRunCharge E :=
  match R.law with
  | none => R
  | some L =>
    let T := samplingThinManyCharged y ((Finset.univ : Finset E).sort (·≤·)) L
    ⟨some T.value,R.scalars+T.ratOps,R.conflicts⟩

theorem sampling_adaptive_finish_charged_result (y : E→ℚ) (R : SamplingAdaptiveRunCharge E) :
    (samplingAdaptiveFinishCharged y R).law=
      R.law.map (thinMany y ((Finset.univ : Finset E).sort (·≤·))) := by
  unfold samplingAdaptiveFinishCharged
  cases H : R.law
  · simp only [H,Option.map_none] <;> rfl
  · simp only [H,Option.map_some,sampling_thin_many_charged_result] <;> rfl

theorem sampling_adaptive_finish_charged_bound (y : E→ℚ) (R : SamplingAdaptiveRunCharge E) (T : ℕ)
    (H : ∀ L,R.law=some L → L.length≤T) :
    (samplingAdaptiveFinishCharged y R).scalars ≤ R.scalars+Fintype.card E*(3*(T+Fintype.card E)+1) ∧
      (samplingAdaptiveFinishCharged y R).conflicts=R.conflicts := by
  unfold samplingAdaptiveFinishCharged
  cases WR : R.law with
  | none => exact ⟨Nat.le_add_right _ _,rfl⟩
  | some L =>
    have Q := sampling_thin_many_charged_budget y ((Finset.univ : Finset E).sort (·≤·)) L
    have LT := H L WR
    have S : ((Finset.univ : Finset E).sort (·≤·)).length=Fintype.card E := by simp
    rw [S] at Q
    refine ⟨Nat.add_le_add_left (Q.trans ?_) _,rfl⟩
    gcongr


#print axioms sampling_adaptive_finish_charged_result
#print axioms sampling_adaptive_finish_charged_bound
end FKS

