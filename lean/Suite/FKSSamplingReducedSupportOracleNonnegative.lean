import Suite.FKSSamplingReducedSupportOracle
import Suite.FKSSamplingActualFiniteRunNonnegative

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem sampling_reduced_support_from_true_stability_nonnegative_prices :
    ∃ K : ℕ,∃ C : ℝ,0<C ∧ ∀ (ed : E → Finset V) (x : E → ℝ) (y : E → ℚ) (n : ℕ),
      2 ≤ n  →  E  →  Fintype.card E ≤ n  →  (∀ i,(y i:ℝ)=edgeMass ed x i)  → 
      (∀ i,0 ≤ y i∧y i ≤ 1)  →  HasReducedSamplingGap ed x n  →  (∀ e,(ed e).Nonempty)  → 
      (∀ L,SamplingListProbability ed L → ∀ h : E → ℝ, (∀ e,0≤h e) →
        ActualSamplingStableComparison ed h (actualSamplingListLaw (actualListClip y L)) n)  → 
      ∃ (steps : List (Finset E×ℕ)) (I : Type) (inst : Fintype I) (m : I → Finset E) (w : I → ℚ),
        (steps.length:ℝ) ≤ C*(n:ℝ)^K ∧
        @Fintype.card I inst ≤ Fintype.card E+1 ∧ (∀ i,Matching ed (m i)) ∧
        (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧ ∀ e,(∑ i,if e∈m i then w i else 0)=y e := by
  obtain ⟨K,C,hC,H⟩ := sampling_iteration_fuel_polynomial
  refine ⟨K,C,hC,?_⟩
  intro ed x y n hn e₀ hnE hY hy hRed hne hStable
  obtain ⟨N,hPoly,hCut⟩ := H n hn
  obtain ⟨steps,L,hSteps,hL,hMarg,_⟩ :=
    actual_reduced_rational_sampler_exact_from_stability_nonnegative_prices ed x y n N hn e₀ hnE hY hy hRed hne hStable hCut
  obtain ⟨I,inst,m,w,hI,hm,hw,hP,hExact⟩ := sampling_compress_actual_rational_list ed L hL y hMarg
  letI := inst
  have hN : (steps.length:ℝ) ≤ (N:ℝ) := by exact_mod_cast hSteps
  exact ⟨steps,I,inst,m,w,hN.trans hPoly,hI,hm,hw,hP,hExact⟩

#print axioms sampling_reduced_support_from_true_stability_nonnegative_prices
end
end FKS
