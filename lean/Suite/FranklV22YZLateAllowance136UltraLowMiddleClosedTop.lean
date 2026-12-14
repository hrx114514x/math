import Suite.FranklV22YZLateAllowance136UltraHighDecreasingJoin
import Suite.FranklV22YZLateAllowance136TailCoverage
import Suite.FranklV22YZLateAllowance136OriginalSingletons

namespace FranklV22YZLateAllowance136UltraLowMiddleClosedTop
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136UltraHighDecreasing (ultraHighEdge)
open FranklV22YZLateAllowance136UltraHighDecreasingJoin
open FranklV22YZLateAllowance136HighEndpointCover
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ bitEntropy_eq_bin)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateAtomBox (A0_antitone_closed)
open FranklV22YZLateActualPairDerivative (weight)

def lowMidX : QInterval := ⟨0.20,0.32⟩
set_option maxRecDepth 8000 in
theorem low_mid_top_endpoint_A : endpointBand profileA qBandA lowMidX 0.0005 14=true := by native_decide
set_option maxRecDepth 8000 in
theorem low_mid_top_endpoint_B : endpointBand profileB qBandB lowMidX 0.0005 14=true := by native_decide
theorem low_mid_top_decreasing_A : preciseDerivativeBand profileA qBandA lowMidX 10=true := by native_decide
theorem low_mid_top_decreasing_B : preciseDerivativeBand profileB qBandB lowMidX 10=true := by native_decide

private theorem native_A_coarse : coarseRowCheck profileA=true := by native_decide
private theorem native_B_coarse : coarseRowCheck profileB=true := by native_decide

private theorem weight_one_valid {q x : ℝ}
    (X : x∈Ioo (0:ℝ) 1) (Q : q∈Ioo (0:ℝ) 1) (xq : x≤q) :
    weight (A0 q) x 1∈Icc (0:ℝ) 1 ∧
      weight (A0 q) x 1*A0 x+(1-weight (A0 q) x 1)*A0 1=A0 q := by
  have E : A0 1=0 := by unfold A0; rw [bitEntropy_eq_bin,binEntropy_one,zero_div]
  have xp : 0<A0 x := by unfold A0; rw [bitEntropy_eq_bin]; exact div_pos (binEntropy_pos X.1 X.2) X.1
  have qp : 0<A0 q := by unfold A0; rw [bitEntropy_eq_bin]; exact div_pos (binEntropy_pos Q.1 Q.2) Q.1
  have H := A0_antitone_closed ⟨X.1,X.2.le⟩ ⟨Q.1,Q.2.le⟩ xq
  rw [show weight (A0 q) x 1=A0 q/A0 x by simp only [weight,E,sub_zero],E,mul_zero,add_zero]
  exact ⟨⟨div_nonneg qp.le xp.le,(div_le_one xp).2 H⟩,div_mul_cancel₀ _ xp.ne'⟩


theorem actual_profileA_low_mid_entire_top_collar {q x y w : ℝ}
    (HQ : Holds qBandA q) (HX : Holds lowMidX x) (HY : Holds ultraHighEdge y)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<twoAtoms (indepWeight (profileA.m:ℝ)) sourceΓ (profileA.m:ℝ) trueK
      (profileA.tau:ℝ) trueDelta (beta/(profileA.m:ℝ)) (profileA.eta:ℝ)
      (offset profileA.allowance (profileA.m:ℝ)/(profileA.m:ℝ)^2) x y w := by
  have X := HX
  have Q := HQ
  norm_num [Holds,lowMidX,qBandA,Rat.cast_ofScientific] at X Q
  have x1 : x∈Ioo (0:ℝ) 1 := ⟨by linarith [X.1],by linarith [X.2]⟩
  have q1 : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have xq : x≤q := by linarith [X.2,Q.1]
  have qy : q≤0.9999 := by linarith [Q.2]
  have M : (profileA.m:ℝ)∈Ioo 0 1 := by norm_num [profileA,Rat.cast_ofScientific]
  obtain ⟨a0,_,_,_,_,_,d0,d1⟩ := coarseRowCheck_sound M native_A_coarse
  have root : 0≤(profileA.tau:ℝ)^2-trueDelta*0.09/(profileA.m:ℝ)^2 := by
    norm_num [profileA,Rat.cast_ofScientific]
    linarith only [d1]
  obtain ⟨W,E⟩ := weight_one_valid x1 q1 xq
  have L := endpointBand_sound 14 M ((by norm_num : (0:ℝ)≤1).trans a0) HQ HX
    ⟨x1.1,x1.2.le⟩ W E low_mid_top_endpoint_A
  have U := actual_precise_high_collar_reduces_to_y_one 10 M
    ⟨x1.1,x1.2.le⟩ x1.2 ⟨q1.1,q1.2.le⟩ xq qy ((by norm_num : (0:ℝ)≤1).trans a0)
    (by norm_num [profileA,Rat.cast_ofScientific]) (by norm_num [profileA,Rat.cast_ofScientific])
    d0 root HQ HX HY low_mid_top_decreasing_A Fit
  simpa only [Rat.cast_ofScientific] using L.trans_le U

theorem actual_profileB_low_mid_entire_top_collar {q x y w : ℝ}
    (HQ : Holds qBandB q) (HX : Holds lowMidX x) (HY : Holds ultraHighEdge y)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<twoAtoms (indepWeight (profileB.m:ℝ)) sourceΓ (profileB.m:ℝ) trueK
      (profileB.tau:ℝ) trueDelta (beta/(profileB.m:ℝ)) (profileB.eta:ℝ)
      (offset profileB.allowance (profileB.m:ℝ)/(profileB.m:ℝ)^2) x y w := by
  have X := HX
  have Q := HQ
  norm_num [Holds,lowMidX,qBandB,Rat.cast_ofScientific] at X Q
  have x1 : x∈Ioo (0:ℝ) 1 := ⟨by linarith [X.1],by linarith [X.2]⟩
  have q1 : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have xq : x≤q := by linarith [X.2,Q.1]
  have qy : q≤0.9999 := by linarith [Q.2]
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  obtain ⟨a0,_,_,_,_,_,d0,d1⟩ := coarseRowCheck_sound M native_B_coarse
  have root : 0≤(profileB.tau:ℝ)^2-trueDelta*0.09/(profileB.m:ℝ)^2 := by
    norm_num [profileB,Rat.cast_ofScientific]
    linarith only [d1]
  obtain ⟨W,E⟩ := weight_one_valid x1 q1 xq
  have L := endpointBand_sound 14 M ((by norm_num : (0:ℝ)≤1).trans a0) HQ HX
    ⟨x1.1,x1.2.le⟩ W E low_mid_top_endpoint_B
  have U := actual_precise_high_collar_reduces_to_y_one 10 M
    ⟨x1.1,x1.2.le⟩ x1.2 ⟨q1.1,q1.2.le⟩ xq qy ((by norm_num : (0:ℝ)≤1).trans a0)
    (by norm_num [profileB,Rat.cast_ofScientific]) (by norm_num [profileB,Rat.cast_ofScientific])
    d0 root HQ HX HY low_mid_top_decreasing_B Fit
  simpa only [Rat.cast_ofScientific] using L.trans_le U

end FranklV22YZLateAllowance136UltraLowMiddleClosedTop
#print axioms FranklV22YZLateAllowance136UltraLowMiddleClosedTop.actual_profileA_low_mid_entire_top_collar
#print axioms FranklV22YZLateAllowance136UltraLowMiddleClosedTop.actual_profileB_low_mid_entire_top_collar
