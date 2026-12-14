import Suite.FKSSamplingEnumerationBudget
import Suite.FKSSamplingProgressLawGap

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- A concrete matching in the polynomial list, provided only the named
one-price stable comparison from the geometric section. -/
theorem actual_sampling_enumerated_progress_of_law_gap (ed : E→Finset V) (h : E→ℝ)
    (P : Finset E→ℝ) (n : ℕ) (hn : 2≤n)
    (hP : Law ed P) (hc : ∀ m,0<P m→m.card≤n)
    (hh : ∀ e,0≤h e) (hh1 : ∀ e,h e≤1) (hne : ∀ e,(ed e).Nonempty)
    (g : E) (hg : h g=1) (hRed : HasSamplingLawCliqueGap ed P n) (hStable : ActualSamplingStableComparison ed h P n) :
    ∃ m∈samplingMoveEnumeration ed h P, Matching ed m ∧
      (∑ e,h e*marginal P e)+samplingLambda n<samplingPrice h m := by
  obtain ⟨m,hm,HG⟩ := actual_sampling_progress_from_law_gap_and_stability ed h P n hn
    hP.2.1 hP.1 hc hh hh1 hne g hg hRed hStable
  rw [sampling_mean_eq_marginal_value] at HG
  exact ⟨m,(mem_samplingMoveEnumeration ed h P hh m).mpr hm,actual_sampling_move_matching ed h P hP m hm,HG⟩

#print axioms actual_sampling_enumerated_progress_of_law_gap
end
end FKS
