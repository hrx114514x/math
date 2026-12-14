import Suite.FKSSamplingActualIteration
import Suite.FKSSamplingOracleClipCharge
import Suite.FKSSamplingThinManyTraceWidth

namespace FKS
open LeanSuite.SamplingThinning
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3700000
variable {V E : Type} [DecidableEq V] [Fintype V] [LinearOrder E] [Fintype E]

theorem sampling_sorted_clip_charged_width (ed : E→Finset V) (y : E→ℚ)
    (L : List (SamplingAtom E)) (D : ℕ) (hL : SamplingListProbability ed L)
    (hGrid : ∀ a∈L,denominatorGrid D a.1)
    (hY : ∀ e,denominatorGrid D (y e)∧0≤y e) :
    ∀ q∈(samplingSortedClipCharged y L).amounts,denominatorGrid D q∧0≤q∧q≤1 := by
  let keys := (Finset.univ : Finset E).sort (·≤·)
  let req := samplingGaussianCache keys (fun e=>min (y e) (listSampleMarginal e L))
  have hKeys (e : E) : e∈keys := by simp [keys]
  have hReq : req=(fun e=>min (y e) (listSampleMarginal e L)) := sampling_gaussian_cache_eq keys hKeys _
  have hT : total L≤1 := hL.2.le
  have ht (e : E) (he : e∈keys) :
      denominatorGrid D (req e)∧0≤req e∧req e≤listSampleMarginal e L := by
    obtain ⟨hG,hY0⟩ := hY e
    have hM := denominatorGrid_marginal D e L hGrid
    have hM0 := (actual_sampling_list_marginal_between_zero_one ed L hL.1 hL.2 e).1
    rw [hReq]
    refine ⟨?_,le_min hY0 hM0,min_le_right _ _⟩
    change denominatorGrid D (min (y e) (listSampleMarginal e L))
    by_cases H : y e≤listSampleMarginal e L
    · rwa [min_eq_left H]
    · simpa only [min_eq_right (le_of_not_ge H)] using hM
  exact sampling_thin_many_charged_width D req (Matching ed) (sampling_matching_erase ed)
    keys L hL.1 hT hGrid ht

#print axioms sampling_sorted_clip_charged_width
end FKS
