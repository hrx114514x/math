import Suite.FranklV22YZB22K5UpperCommonBand720To725
import Suite.FranklV22YZB22K5UpperExactP930To960Q720To725
import Suite.FranklV22YZB22K5UpperExactP960To985Q720To725
import Suite.FranklV22YZB22K5UpperExactP985To997Q720To725

namespace FranklV22YZB22K5UpperExactP800To997Q720To725
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

theorem actual_K5_upper_band {p q : ℝ}
    (P : p ∈ Icc (0.80:ℝ) 0.997) (Q : q ∈ Icc (0.720:ℝ) 0.725) : GH5 q p<G sourceS q p := by
  by_cases A : p≤(0.93:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand720To725.actual_K5_all_q_common_band ⟨P.1,A⟩ Q
  by_cases B : p≤(0.96:ℝ)
  · exact FranklV22YZB22K5UpperExactP930To960Q720To725.actual_K5_all_q_common_band
     ⟨le_of_not_ge A,B⟩ Q
  by_cases C : p≤(0.985:ℝ)
  · exact FranklV22YZB22K5UpperExactP960To985Q720To725.actual_K5_all_q_common_band
     ⟨le_of_not_ge B,C⟩ Q
  exact FranklV22YZB22K5UpperExactP985To997Q720To725.actual_K5_all_q_common_band
     ⟨le_of_not_ge C,P.2⟩ Q
end FranklV22YZB22K5UpperExactP800To997Q720To725
#print axioms FranklV22YZB22K5UpperExactP800To997Q720To725.actual_K5_upper_band
