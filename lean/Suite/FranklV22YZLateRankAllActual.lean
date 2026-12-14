import Suite.FranklV22YZLateRankConjugate
import Suite.FranklV22YZLateRankMeanMonotone

namespace FranklV22YZLateRankAllActual
open Real Set FranklV10MaskedConstants FranklV10MaskedCurvature
open FranklV22YZLateRankConjugate (adjustedRank original_rank_conjugate_cap_00009)
open FranklV22YZLateRankMeanMonotone (normRank literal_rank_not_smaller_than_reference)

private def s : ℝ := 0.6112
noncomputable def θ : ℝ := ((1/2:ℝ)-s*s)/(s-s*s)-0.014
private noncomputable def r : ℝ := 1-θ
private noncomputable def z (v : ℝ) := θ*s+r*(s*s+v)
private def y (v : ℝ) := s*s+v

theorem normative_reference_rank (v : ℝ) : normRank θ s v s=adjustedRank v := by
  have A (x : ℝ) : s^2+x=y x := by unfold y; ring
  change (bitEntropy (θ*s+(1-θ)*(s^2+v))-bitEntropy (θ*s+(1-θ)*(s^2+0)))/(1-θ)-
    (bitEntropy (s^2+v)-bitEntropy (s^2+0))-
    (entropySlope (θ*s+(1-θ)*(s^2+0))-entropySlope (s^2+0))*v=_
  simp only [A]
  change (bitEntropy (z v)-bitEntropy (z 0))/r-(bitEntropy (y v)-bitEntropy (y 0))-
    (entropySlope (z 0)-entropySlope (y 0))*v =
    (bitEntropy (z v)-bitEntropy (z 0))/r-(bitEntropy (y v)-bitEntropy (y 0))+
      (entropySlope (y 0)-entropySlope (z 0))*v
  ring

theorem original_B5_rank_conjugate_all_actual_means {m v : ℝ}
    (M : 0.6112≤m) (M1 : m<1) (V0 : 0≤v) (V1 : v≤m*(1-m)) :
    2.12392*(0.014*v-normRank θ 0.6112 v m)<0.00009 := by
  have T : θ∈Ioo (0:ℝ) 1 := by norm_num [θ,s]
  have VV : v≤(0.6112:ℝ)*(1-0.6112) := by
    apply V1.trans
    nlinarith [mul_nonneg (sub_nonneg.mpr M) (show 0≤m+0.6112-1 by linarith)]
  have H := literal_rank_not_smaller_than_reference T
    (by norm_num : (1/2:ℝ)≤0.6112) M M1 V0 V1
  change normRank θ s v s≤normRank θ s v m at H
  rw [normative_reference_rank] at H
  apply lt_of_le_of_lt _ (original_rank_conjugate_cap_00009 v ⟨V0,VV⟩)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left H _) (by norm_num)

end FranklV22YZLateRankAllActual
#print axioms FranklV22YZLateRankAllActual.original_B5_rank_conjugate_all_actual_means
