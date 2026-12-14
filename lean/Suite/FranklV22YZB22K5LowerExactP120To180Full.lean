import Suite.FranklV22YZB22K5ActualLowerTrialBandLow
import Suite.FranklV22YZB22K5LowerExactP120To180Q725To750
import Suite.FranklV22YZB22K5LowerExactP120To180Q750To775
import Suite.FranklV22YZB22K5ActualLowerTrialBandHigh

namespace FranklV22YZB22K5LowerExactP120To180Full
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

theorem actual_K5_whole_fit_lower_band {p q : ℝ}
    (P : p ∈ Icc (0.12 : ℝ) 0.18) (Q : q ∈ Icc (0.700 : ℝ) 0.800) :
    GH5 q p < G sourceS q p ∧ p < q^2 - 0.055 := by
  by_cases A : q ≤ (0.725 : ℝ)
  · exact FranklV22YZB22K5ActualLowerTrialBandLow.actual_K5_lower_trial_band P ⟨Q.1,A⟩
  by_cases B : q ≤ (0.750 : ℝ)
  · exact FranklV22YZB22K5LowerExactP120To180Q725To750.actual_K5_lower_trial_band P
      ⟨le_of_not_ge A,B⟩
  by_cases C : q ≤ (0.775 : ℝ)
  · exact FranklV22YZB22K5LowerExactP120To180Q750To775.actual_K5_lower_trial_band P
      ⟨le_of_not_ge B,C⟩
  exact FranklV22YZB22K5ActualLowerTrialBandHigh.actual_K5_lower_trial_band P ⟨le_of_not_ge C,Q.2⟩

end FranklV22YZB22K5LowerExactP120To180Full
#print axioms FranklV22YZB22K5LowerExactP120To180Full.actual_K5_whole_fit_lower_band
