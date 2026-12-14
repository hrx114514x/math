import Suite.FranklV22YZB22K5UpperExactP687To700Q795To800Fast
import Suite.FranklV22YZB22K5UpperExactP700To800Q795To800
import Suite.FranklV22YZB22K5UpperCommonBand795To800
import Suite.FranklV22YZB22K5UpperExactP930To960Q795To800
import Suite.FranklV22YZB22K5UpperExactP960To985Q795To800
import Suite.FranklV22YZB22K5UpperExactP985To997Q795To800
import Suite.FranklV22YZB22K5UpperExactP997To9999Q795To800Fast
import Suite.FranklV22YZB22K5ActualRightCollar

namespace FranklV22YZB22K5UpperAllQ795To800
open Set
open FranklV22YZB22K5EntropyContact (GH5)
open FranklV22YZB39ActualSlope (G)
open FranklV22YZEarlyRawTransfer (sourceS)

theorem actual_K5_entire_upper_region {p q : ℝ}
    (Q : q∈Icc (0.795:ℝ) 0.800) (P : p≤1) (O : q^2+0.055<p) :
    GH5 q p<G sourceS q p := by
  have q0 : 0≤q := (by norm_num : (0:ℝ)≤0.795).trans Q.1
  have B : (0.795:ℝ)^2≤q^2 := (sq_le_sq₀ (by norm_num) q0).mpr Q.1
  have L : (0.687:ℝ)≤p := by linarith only [O,B]
  by_cases A0 : p≤(0.70:ℝ)
  · exact FranklV22YZB22K5UpperExactP687To700Q795To800Fast.actual_K5_all_q_common_band ⟨L,A0⟩ Q O
  by_cases A1 : p≤(0.80:ℝ)
  · exact FranklV22YZB22K5UpperExactP700To800Q795To800.actual_K5_all_q_common_band ⟨le_of_not_ge A0,A1⟩ Q
  by_cases A2 : p≤(0.93:ℝ)
  · exact FranklV22YZB22K5UpperCommonBand795To800.actual_K5_all_q_common_band ⟨le_of_not_ge A1,A2⟩ Q
  by_cases A3 : p≤(0.96:ℝ)
  · exact FranklV22YZB22K5UpperExactP930To960Q795To800.actual_K5_all_q_common_band ⟨le_of_not_ge A2,A3⟩ Q
  by_cases A4 : p≤(0.985:ℝ)
  · exact FranklV22YZB22K5UpperExactP960To985Q795To800.actual_K5_all_q_common_band ⟨le_of_not_ge A3,A4⟩ Q
  by_cases A5 : p≤(0.997:ℝ)
  · exact FranklV22YZB22K5UpperExactP985To997Q795To800.actual_K5_all_q_common_band ⟨le_of_not_ge A4,A5⟩ Q
  by_cases A6 : p≤(0.9999:ℝ)
  · exact FranklV22YZB22K5UpperExactP997To9999Q795To800Fast.actual_K5_all_q_common_band
      ⟨le_of_not_ge A5,A6⟩ Q
  exact FranklV22YZB22K5Endpoint.actual_K5_right_collar ⟨le_of_not_ge A6,P⟩
    ⟨(by norm_num : (0.700:ℝ)≤0.795).trans Q.1,Q.2⟩

end FranklV22YZB22K5UpperAllQ795To800
#print axioms FranklV22YZB22K5UpperAllQ795To800.actual_K5_entire_upper_region
