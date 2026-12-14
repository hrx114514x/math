import Suite.FranklV22YZB22K5LowerExactP040To120Q700To725
import Suite.FranklV22YZB22K5LowerExactP030To120Q725To750
import Suite.FranklV22YZB22K5LowerExactP040To120Q750To775
import Suite.FranklV22YZB22K5LowerExactP040To120Q775To800
import Suite.FranklV22YZB22K5LowerExactP120To180Full
import Suite.FranklV22YZB22K5LowerExactP180To300Q700To725
import Suite.FranklV22YZB22K5LowerExactP180To300Q725To750
import Suite.FranklV22YZB22K5LowerExactP180To300Q750To775
import Suite.FranklV22YZB22K5LowerExactP180To300Q775To800
import Suite.FranklV22YZB22K5ZeroCollarExtension04

namespace FranklV22YZB22K5LowerExactP040To300Full
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

theorem from_04_to_12 {p q : ℝ}
    (P : p∈Icc (0.04:ℝ) 0.12) (Q : q∈Icc (0.700:ℝ) 0.800) :
    GH5 q p<G sourceS q p ∧ p<q^2-0.055 := by
  by_cases A : q≤(0.725:ℝ)
  · exact FranklV22YZB22K5LowerExactP040To120Q700To725.actual_K5_lower_trial_band P ⟨Q.1,A⟩
  by_cases B : q≤(0.750:ℝ)
  · exact FranklV22YZB22K5LowerExactP030To120Q725To750.actual_K5_lower_trial_band
      ⟨(by norm_num : (0.03:ℝ)≤0.04).trans P.1,P.2⟩ ⟨le_of_not_ge A,B⟩
  by_cases C : q≤(0.775:ℝ)
  · exact FranklV22YZB22K5LowerExactP040To120Q750To775.actual_K5_lower_trial_band P
      ⟨le_of_not_ge B,C⟩
  exact FranklV22YZB22K5LowerExactP040To120Q775To800.actual_K5_lower_trial_band P
     ⟨le_of_not_ge C,Q.2⟩

theorem from_18_to_30 {p q : ℝ}
    (P : p∈Icc (0.18:ℝ) 0.30) (Q : q∈Icc (0.700:ℝ) 0.800) :
    GH5 q p<G sourceS q p ∧ p<q^2-0.055 := by
  by_cases A : q≤(0.725:ℝ)
  · exact FranklV22YZB22K5LowerExactP180To300Q700To725.actual_K5_lower_trial_band P ⟨Q.1,A⟩
  by_cases B : q≤(0.750:ℝ)
  · exact FranklV22YZB22K5LowerExactP180To300Q725To750.actual_K5_lower_trial_band P
      ⟨le_of_not_ge A,B⟩
  by_cases C : q≤(0.775:ℝ)
  · exact FranklV22YZB22K5LowerExactP180To300Q750To775.actual_K5_lower_trial_band P
      ⟨le_of_not_ge B,C⟩
  exact FranklV22YZB22K5LowerExactP180To300Q775To800.actual_K5_lower_trial_band P
     ⟨le_of_not_ge C,Q.2⟩

/-- Entire fitting interval and every real p in the checked lower collar. -/
theorem original_K5_whole_fit_lower_030 {p q : ℝ}
    (P : p∈Ioc (0:ℝ) 0.30) (Q : q∈Icc (0.700:ℝ) 0.800) :
    GH5 q p<G sourceS q p ∧ p<q^2-0.055 := by
  by_cases A : p≤(0.04:ℝ)
  · exact FranklV22YZB22K5ZeroCollarExtension04.original_K5_full_fit_collar_04 ⟨P.1,A⟩ Q
  by_cases B : p≤(0.12:ℝ)
  · exact from_04_to_12 ⟨le_of_not_ge A,B⟩ Q
  by_cases C : p≤(0.18:ℝ)
  · exact FranklV22YZB22K5LowerExactP120To180Full.actual_K5_whole_fit_lower_band
      ⟨le_of_not_ge B,C⟩ Q
  exact from_18_to_30 ⟨le_of_not_ge C,P.2⟩ Q
end FranklV22YZB22K5LowerExactP040To300Full
#print axioms FranklV22YZB22K5LowerExactP040To300Full.original_K5_whole_fit_lower_030
