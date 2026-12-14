import Suite.FKSSamplingAdaptiveTerminalCharge

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 250000
set_option maxRecDepth 2200
attribute [local irreducible] samplingAdaptiveFuel samplingAdaptiveAcceptCap samplingExplicitBitCap
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

theorem sampling_adaptive_reduced_charged_cost_closed (ed : E→Finset V) (x : E→ℝ) (y : E→ℚ)
    (n : ℕ) (hn : 2≤n) (e₀ : E) (hnE : Fintype.card E≤n)
    (hY : ∀ i,(y i:ℝ)=edgeMass ed x i) (hy : ∀ i,0≤y i)
    (hRed : HasReducedSamplingGap ed x n) (hne : ∀ e,(ed e).Nonempty)
    (hStable : ∀ (L : List (SamplingAtom E)), SamplingListProbability ed L →
      ∀ h : E→ℝ, (∀ e,0≤h e) →
        ActualSamplingStableComparison ed h (actualSamplingListLaw (samplingSortedClip y L)) n) :
    let B := samplingExplicitBitCap n+1
    let F := samplingAdaptiveFuel n
    let T := 1+F
    let m := Fintype.card E
    let U := samplingAdaptiveReducedOutputCharged ed y n e₀
    U.scalars≤(F+1)*(m*(T+1)+samplingAdaptiveStepScalarBudget m T B)+m*(3*(T+m)+1) ∧
    U.conflicts≤F*samplingReducedUpdateConflictBudget m T := by
  let g : ℚ := 1/(8*(n:ℚ))
  let L₀ : List (SamplingAtom E) := [(1,∅)]
  have hL : SamplingListProbability ed L₀ := by
    constructor
    · intro a ha
      have H : a=(1,∅) := List.mem_singleton.mp ha
      subst a
      refine ⟨by norm_num,?_⟩
      intro i hi
      exact (Finset.not_mem_empty i hi).elim
    · norm_num [L₀,samplingListMass,total]
  obtain ⟨_,⟨_,HK⟩,_,_⟩ := sampling_rational_update_parameter_bounds n hn
  have O : samplingLambdaRat n≤1 := by unfold samplingKappaRat at HK; linarith only [HK]
  have NP : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have G : samplingGammaRat n≤g := by
    unfold samplingGammaRat g
    exact div_le_div_of_nonneg_right O (by positivity)
  exact sampling_adaptive_finish_run_charged_budget ed x y n hn e₀ hnE hY hy hRed hne hStable
    (samplingAdaptiveFuel n) (1+samplingAdaptiveFuel n) g L₀ hL G le_rfl

#print axioms sampling_adaptive_reduced_charged_cost_closed

end FKS

