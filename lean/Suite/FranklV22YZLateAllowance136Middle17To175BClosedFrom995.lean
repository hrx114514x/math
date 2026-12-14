import Suite.FranklV22YZLateAllowance136EarlyHighLocal995
import Suite.FranklV22YZLateAllowance136TailCoverage
import Suite.FranklV22YZLateAllowance136OriginalSingletons

namespace FranklV22YZLateAllowance136Middle17To175BClosedFrom995
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136HighEdgeNumerics
open FranklV22YZLateAllowance136EarlyHighLocal995
open FranklV22YZLateAllowance136HighEndpointCover
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ bitEntropy_eq_bin)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateAtomBox (A0_antitone_closed)
open FranklV22YZLateActualPairDerivative (weight)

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


def lastX : QInterval := ⟨0.17,0.175⟩

theorem lastGuard : guarded profileB qBandB lastX 4=true := by native_decide

theorem actual_profileB_closed_from995 {q x y w : ℝ}
    (HQ : Holds qBandB q) (HX : Holds lastX x) (HY : Holds collar y)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<twoAtoms (indepWeight (profileB.m:ℝ)) sourceΓ (profileB.m:ℝ) trueK
      (profileB.tau:ℝ) trueDelta (beta/(profileB.m:ℝ)) (profileB.eta:ℝ)
      (offset profileB.allowance (profileB.m:ℝ)/(profileB.m:ℝ)^2) x y w := by
  have X := HX
  have Q := HQ
  norm_num [Holds,lastX,qBandB,Rat.cast_ofScientific] at X Q
  have x1 : x∈Ioo (0:ℝ) 1 := ⟨by linarith [X.1],by linarith [X.2]⟩
  have q1 : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have xq : x≤q := by linarith [X.2,Q.1]
  have qy : q≤0.995 := by linarith [Q.2]
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  obtain ⟨a0,_,_,_,_,_,d0,d1⟩ := coarseRowCheck_sound M native_B_coarse
  have root : 0≤(profileB.tau:ℝ)^2-trueDelta*0.09/(profileB.m:ℝ)^2 := by
    norm_num [profileB,Rat.cast_ofScientific]
    linarith only [d1]
  obtain ⟨W,E⟩ := weight_one_valid x1 q1 xq
  have Hsmall : Holds smallRateCore x := by
    norm_num [Holds,smallRateCore,Rat.cast_ofScientific]
    exact ⟨by linarith [X.1],by linarith [X.2]⟩
  have L := endpointBand_sound 14 M ((by norm_num : (0:ℝ)≤1).trans a0) HQ Hsmall
    ⟨x1.1,x1.2.le⟩ W E original_profileB_entire_high_edge_endpoint_numeric
  have U := actual_reduces_to_one 4 M
    ⟨x1.1,x1.2.le⟩ x1.2 ⟨q1.1,q1.2.le⟩ xq qy ((by norm_num : (0:ℝ)≤1).trans a0)
    (by norm_num [profileB,Rat.cast_ofScientific]) (by norm_num [profileB,Rat.cast_ofScientific])
    d0 root HQ HX HY lastGuard Fit
  simpa only [Rat.cast_ofScientific] using L.trans_le U

end FranklV22YZLateAllowance136Middle17To175BClosedFrom995
#print axioms FranklV22YZLateAllowance136Middle17To175BClosedFrom995.actual_profileB_closed_from995

