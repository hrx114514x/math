import Suite.FKSSamplingOracleRunCharge
import Suite.FKSSamplingDeterministicReducedExact

namespace FKS
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5300000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

structure SamplingReducedOutputCharge (E : Type) where
  law : List (SamplingAtom E)
  ratOps : ℕ
  conflictChecks : ℕ

/-- Observed reduced output: charged candidate updates, their explicit
series-law replay, and exact final thinning. The replay is charged
separately because the original reduced-output code builds it again. -/
def samplingDeterministicReducedOutputCharged (ed : E→Finset V) (y : E→ℚ) (n B N : ℕ)
    (e₀ : E) : SamplingReducedOutputCharge E :=
  let L₀ : List (SamplingAtom E) := [(1,∅)]
  let R := samplingDeterministicRunCharged ed y n B e₀ N L₀
  let T := seriesLaw L₀ R.steps
  let U := samplingThinManyCharged y ((Finset.univ : Finset E).sort (·≤·)) T
  ⟨U.value,R.ratOps+N*(2*(N+1)+B+1)+U.ratOps,R.conflictChecks⟩

theorem sampling_deterministic_reduced_output_charged_result (ed : E→Finset V) (y : E→ℚ)
    (n B N : ℕ) (e₀ : E) :
    (samplingDeterministicReducedOutputCharged ed y n B N e₀).law=
      samplingDeterministicReducedOutput ed y n B N e₀ := by
  simp only [samplingDeterministicReducedOutputCharged,samplingDeterministicReducedOutput,
    sampling_deterministic_run_charged_result,sampling_thin_many_charged_result]

/-- Complete reduced-phase rational/query budget. The candidate part
is charged on the actual growing sparse support, and the actual final
thinning is charged by the proven dyadic-series list budget. -/
theorem sampling_deterministic_reduced_output_charged_budget (ed : E→Finset V) (x : E→ℝ)
    (y : E→ℚ) (n B N : ℕ) (hn : 2≤n) (e₀ : E) (hnE : Fintype.card E≤n)
    (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i∧y i≤1)
    (hRed : HasReducedSamplingGap ed x n) (hne : ∀ e,(ed e).Nonempty)
    (hExp : (1/2:ℚ)^B≤samplingKappaRat n*samplingGammaRat n/(2*(n:ℚ)))
    (hStable : ∀ L, SamplingListProbability ed L→∀ h : E→ℝ, (∀ e,0≤h e) →
      ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n) :
    let m := Fintype.card E
    (samplingDeterministicReducedOutputCharged ed y n B N e₀).ratOps≤
      N*(samplingReducedUpdateRatBudget m (1+N) B+(2*(N+1)+B+1))+
      N*(2*(N+1)+B+1)+m*(3*(1+N+m)+1) ∧
    (samplingDeterministicReducedOutputCharged ed y n B N e₀).conflictChecks≤
      N*samplingReducedUpdateConflictBudget m (1+N) := by
  intro m
  let L₀ : List (SamplingAtom E) := [(1,∅)]
  let R := samplingDeterministicRunCharged ed y n B e₀ N L₀
  let T := seriesLaw L₀ R.steps
  have hL : SamplingListProbability ed L₀ := by
    constructor
    · intro a ha
      have H : a=(1,∅) := List.mem_singleton.mp ha
      subst a
      refine ⟨by norm_num,?_⟩
      intro i hi
      exact (Finset.not_mem_empty i hi).elim
    · norm_num [L₀,samplingListMass,total]
  have hBudget := sampling_deterministic_run_charged_budget ed x y L₀ n B N hn e₀ hnE hY hy hL hRed
    hne hExp hStable
  have hCount := (sampling_deterministic_run_correct ed x y L₀ n B N hn e₀ hnE hY hy hL hRed hne hExp
    hStable).1
  have hRL : R.steps.length≤N := by
    unfold R
    rwa [sampling_deterministic_run_charged_result]
  have hDy (a : SamplingAtom E) (ha : a∈L₀) : dyadic 0 a.1 := by
    have H : a=(1,∅) := List.mem_singleton.mp ha
    subst a
    exact ⟨1,by norm_num⟩
  have hTL : T.length≤1+N := by
    have H := (seriesLaw_size_and_dyadic L₀ 0 hDy R.steps).1
    exact H.le.trans (Nat.add_le_add_left hRL 1)
  have hThin := sampling_thin_many_charged_budget y ((Finset.univ : Finset E).sort (·≤·)) T
  have hThin' : (samplingThinManyCharged y ((Finset.univ : Finset E).sort (·≤·)) T).ratOps
      ≤m*(3*(1+N+m)+1) := by
    have H : ((Finset.univ : Finset E).sort (·≤·)).length=m := by simp [m]
    rw [H] at hThin
    exact hThin.trans (by gcongr)
  have hRat : R.ratOps≤N*(samplingReducedUpdateRatBudget m (1+N) B+(2*(N+1)+B+1)) := by
    simpa only [L₀,List.length_singleton,Nat.add_comm 1 N] using hBudget.1
  have hCon : R.conflictChecks≤N*samplingReducedUpdateConflictBudget m (1+N) := hBudget.2
  exact ⟨Nat.add_le_add (Nat.add_le_add_right hRat _) hThin',hCon⟩

#print axioms sampling_deterministic_reduced_output_charged_result
#print axioms sampling_deterministic_reduced_output_charged_budget
end FKS
