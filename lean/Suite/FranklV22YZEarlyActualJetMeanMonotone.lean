import Suite.FranklV22YZEarlyActualJetSourceBridge

namespace FranklV22YZEarlyActualJetMeanMonotone
open FranklV22YZIntervals FranklV22YZEarlyActualJetSourceBridge
open FranklV22YZEarlyActualCenter
open FranklV22YZEarlyOrientationTile (Instr recordOutputs)
open FranklV22YZEarlyActualJet (Jet)

/-- A single actual positive mean-derivative pass on the whole
rectangle reduces the score lower bound to the lower mean edge.
This is an analytic reduction, not an unchecked mesh assertion. -/
theorem mean_mono_of_actual_source_jet (code : List Instr)
    {Q M : QInterval} {q m₀ m₁ : ℝ}
    (hQ : Holds Q q) (hM₀ : Holds M m₀) (hM₁ : Holds M m₁) (hm : m₀≤m₁)
    {J : Jet}
    (H : runHead code (liftSeeds Q 0) (liftSeeds M 1)=some J)
    (nonneg : 0≤J.der.lo) :
    valueOf code q m₀≤valueOf code q m₁ := by
  have hb (m : ℝ) (h : Holds M m) :
      ∃ d,Holds J.der d ∧ HasDerivAt (fun z=>valueOf code q z) d m :=
    (run_head_sem code (fixed_seed hQ m) (moving_seed h) H).2
  obtain ⟨d,hD,hE⟩ := signed_line (valueOf code q) M J.der m₀ m₁ hM₀ hM₁ hb
  have d0 : 0≤d := (Rat.cast_nonneg.mpr nonneg).trans hD.1
  exact sub_nonneg.mp (hE ▸ mul_nonneg d0 (sub_nonneg.mpr hm))

theorem actual_fitted_orientation_mono_in_mean
    {Q M : QInterval} {q m₀ m₁ : ℝ}
    (hQ : Holds Q q) (hM₀ : Holds M m₀) (hM₁ : Holds M m₁) (hm : m₀≤m₁)
    {J : Jet}
    (H : runHead FranklV22YZEarlyLowerSmooth.scoreProgram (liftSeeds Q 0) (liftSeeds M 1)=some J)
    (nonneg : 0≤J.der.lo) :
    (recordOutputs q m₀).1≤(recordOutputs q m₁).1 := by
  have h := mean_mono_of_actual_source_jet _ hQ hM₀ hM₁ hm H nonneg
  simpa only [valueOf,FranklV22YZEarlyLowerSmooth.exact_smooth_score] using h

theorem actual_plain_score_mono_in_mean
    {Q M : QInterval} {q m₀ m₁ : ℝ}
    (hQ : Holds Q q) (hM₀ : Holds M m₀) (hM₁ : Holds M m₁) (hm : m₀≤m₁)
    {J : Jet}
    (H : runHead FranklV22YZEarlyLowerSmooth.plainProgram (liftSeeds Q 0) (liftSeeds M 1)=some J)
    (nonneg : 0≤J.der.lo) :
    (recordOutputs q m₀).2.2.2.2.1≤(recordOutputs q m₁).2.2.2.2.1 := by
  have h := mean_mono_of_actual_source_jet _ hQ hM₀ hM₁ hm H nonneg
  simpa only [valueOf,FranklV22YZEarlyLowerSmooth.exact_smooth_plain] using h

end FranklV22YZEarlyActualJetMeanMonotone

#print axioms FranklV22YZEarlyActualJetMeanMonotone.actual_fitted_orientation_mono_in_mean
