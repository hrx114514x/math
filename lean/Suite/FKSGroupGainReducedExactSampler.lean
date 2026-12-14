import Suite.FKSSamplingFiniteRunLawGap
import Suite.FKSGroupGainSamplerLawGap
import Suite.FKSSamplingReducedSupportOracle

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def gainRankOnlyTarget (ed : E → Finset V) (y : E → ℝ) (e : E) : ℝ :=
  (1+(1/10^28)/((ed e).card:ℝ)^3)*y e

/-- Exact rational law for the rank-raised target on the reduced
instance. Contraction/restoration and the actual perturbed local
stability comparison are separate from the sampler. -/
theorem actual_rank_gain_reduced_sampler_from_stability (ed : E → Finset V)
    (y : E → ℝ) (yPlus : E → ℚ) (n : ℕ) (hn : 5 ≤ n) (e₀ : E)
    (hnE : Fintype.card E ≤ n) (hne : ∀ e,(ed e).Nonempty)
    (hr : ∀ e,1 ≤ (ed e).card∧(ed e).card ≤ n) (hy : ∀ e,0 ≤ y e)
    (hPlus : ∀ e,(yPlus e:ℝ)=gainRankOnlyTarget ed y e)
    (hPlusBounds : ∀ e,0 ≤ yPlus e∧yPlus e ≤ 1)
    (hGap : gainResidualCliqueGap ed Finset.univ y (1/10^6))
    (hStable : ∀ L,SamplingListProbability ed L → ∀ h : E → ℝ,
      ActualSamplingStableComparison ed h (actualSamplingListLaw (actualListClip yPlus L)) n) :
    ∃ (I : Type) (inst : Fintype I) (m : I → Finset E) (w : I → ℚ),
      @Fintype.card I inst ≤ Fintype.card E+1 ∧ (∀ i,Matching ed (m i)) ∧
      (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧ ∀ e,(∑ i,if e∈m i then w i else 0)=yPlus e := by
  have hLawGap (L : List (SamplingAtom E)) (hL : SamplingListProbability ed L) :
      HasSamplingLawCliqueGap ed (actualSamplingListLaw (actualListClip yPlus L)) n := by
    let R := actualListClip yPlus L
    obtain ⟨hV,hMass,hM,_⟩ := actual_list_clip_properties ed L yPlus hL.1 hL.2 (fun e=>(hPlusBounds e).1)
    have HP := actual_sampling_list_is_law ed R hV hMass
    apply gain_reduced_target_produces_actual_sampler_law_gap ed y (actualSamplingListLaw R)
      n hn HP.1 hr hy _ hGap
    intro e
    rw [actual_sampling_list_law_marginal]
    change (listSampleMarginal e (actualListClip yPlus L):ℝ) ≤ _
    rw [hM,Rat.cast_min,hPlus]
    exact min_le_left _ _
  obtain ⟨K,C,_,HF⟩ := sampling_iteration_fuel_polynomial
  have hN : 2 ≤ n := by omega
  obtain ⟨N,_,hCut⟩ := HF n hN
  obtain ⟨_,L,_,hL,hExact,_⟩ := actual_rational_sampler_exact_of_law_gap_and_stability ed yPlus n N hN
    e₀ hnE hPlusBounds hLawGap hne hStable hCut
  exact sampling_compress_actual_rational_list ed L hL yPlus hExact

#print axioms actual_rank_gain_reduced_sampler_from_stability
end
end FKS
