import Suite.FranklV22YZB22K5ActualAllFitTo70
import Suite.FranklV22YZB22K5UpperCommonBandFull
import Suite.FranklV22YZB22K5UpperDirectDerivativeQ700To725
import Suite.FranklV22YZB22K5UpperDirectDerivativeQ725To750
import Suite.FranklV22YZB22K5UpperDirectDerivativeQ750To775
import Suite.FranklV22YZB22K5UpperDirectDerivativeQ775To800

namespace FranklV22YZB22K5ActualAllFitTo93
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZB22K5ActualAllFitTo70 (actual_K5_all_fit_to_70)

theorem actual_K5_all_fit_middle_70_80 {q p : ℝ}
    (Q : q∈Icc (0.700:ℝ) 0.800) (P : p∈Icc (0.70:ℝ) 0.80) :
    GH5 q p≤G sourceS q p := by
  have H : GH5 q 0.70≤G sourceS q 0.70 :=
    actual_K5_all_fit_to_70 Q (by norm_num)
  by_cases A : q ≤ (0.725:ℝ)
  · exact FranklV22YZB22K5UpperDirectDerivativeQ700To725.actual_K5_upper_extend_to_80 ⟨Q.1,A⟩ P H
  by_cases B : q ≤ (0.750:ℝ)
  · exact FranklV22YZB22K5UpperDirectDerivativeQ725To750.actual_K5_upper_extend_to_80 ⟨le_of_not_ge A,B⟩ P H
  by_cases C : q ≤ (0.775:ℝ)
  · exact FranklV22YZB22K5UpperDirectDerivativeQ750To775.actual_K5_upper_extend_to_80 ⟨le_of_not_ge B,C⟩ P H
  exact FranklV22YZB22K5UpperDirectDerivativeQ775To800.actual_K5_upper_extend_to_80 ⟨le_of_not_ge C,Q.2⟩ P H

theorem actual_K5_all_fit_to_93 {q p : ℝ}
    (Q : q∈Icc (0.700:ℝ) 0.800) (P : p∈Ioc (0:ℝ) 0.93) :
    GH5 q p≤G sourceS q p := by
  by_cases A : p≤(0.70:ℝ)
  · exact actual_K5_all_fit_to_70 Q ⟨P.1,A⟩
  by_cases B : p≤(0.80:ℝ)
  · exact actual_K5_all_fit_middle_70_80 Q ⟨le_of_not_ge A,B⟩
  exact (FranklV22YZB22K5UpperCommonBandFull.actual_K5_whole_fit_common_band
    ⟨le_of_not_ge B,P.2⟩ Q).le

end FranklV22YZB22K5ActualAllFitTo93
#print axioms FranklV22YZB22K5ActualAllFitTo93.actual_K5_all_fit_to_93
