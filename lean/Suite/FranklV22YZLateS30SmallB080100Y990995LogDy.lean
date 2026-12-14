import Suite.FranklV22YZLateHighSubintervalFace
import Suite.FranklV22YZLateHighEdgeLogSeams
import Suite.FranklV22YZLateS30SmallB080100Y995999LogDy
import Suite.FranklV22YZLateFittedEntropyCancellation
import Suite.FranklV22YZLateFastCompactCover
import Mathlib.Data.Complex.ExponentialBounds

namespace FranklV22YZLateS30SmallB080100Y990995LogDy
open Real Set FranklV22YZIntervals FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateHighEdgeLogSeams
open FranklV22YZLateHighSubintervalFace
open FranklV22YZLateAtomBox (A0Box A0Box_sound)
open FranklV22YZLateActualPairDerivative (weight)
open FranklV22YZLateFittedEntropyCancellation (exact_weight_entropy_fit)
open FranklV22YZLateOuterPairBoxes (twoAtoms atom_expansion_exact)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateFastCompactCover (genuinePaidPair)

def X : QInterval := ⟨0.08,0.10⟩
def Y : QInterval := ⟨0.990,0.995⟩
def cert : Bool :=
  match rowIntervals profileB,A0Box qBandB with
  | some B,some AQ => boxCover profileB B AQ 4.60 16 X Y
  | _,_ => false

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem numeric : cert=true := by native_decide

private theorem log_point010_le : log (1-(0.990:ℝ))≤ -(4.60:ℝ) := by
  have H : (2:ℝ)^93≤(100:ℝ)^14 := by norm_num
  have L := log_le_log (by positivity : (0:ℝ)<2^93) H
  rw [log_pow,log_pow] at L
  norm_num at L
  rw [show (1-(0.990:ℝ))=(100:ℝ)⁻¹ by norm_num,log_inv]
  linarith only [L,log_two_gt_d9]

private theorem config : coarseRowCheck profileB=true := by native_decide

theorem actual_small_B_990_to_995 {q x y w : ℝ}
    (HQ : Holds qBandB q) (HX : Holds X x) (HY : Holds Y y)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have Q := HQ
  have V := HX
  norm_num [Holds,X,qBandB,Rat.cast_ofScientific] at Q V
  have X0 : x∈Ioo (0:ℝ) 1 := ⟨by linarith [V.1],by linarith [V.2]⟩
  have X1 : x∈Ioc (0:ℝ) 1 := ⟨X0.1,X0.2.le⟩
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have xq : x<q := by linarith only [V.2,Q.1]
  have qe : q≤(0.990:ℝ) := by linarith only [Q.2]
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  obtain ⟨a0,_,_,_,_,_,d0,d1⟩ := coarseRowCheck_sound M config
  have root : 0≤(profileB.tau:ℝ)^2-trueDelta*0.09/(profileB.m:ℝ)^2 := by
    norm_num [profileB,Rat.cast_ofScientific]
    linarith only [d1]
  have G : sourceΓ=0.2224 := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  have cert0 := numeric
  unfold cert at cert0
  split at cert0
  · next B AQ BI EI=>
    obtain ⟨a,b,k,_,_⟩ := rowIntervals_actual_sound profileB M BI
    have C (z : ℝ) (hz : z∈Icc (0.990:ℝ) 0.995) := by
      have Hz : Holds Y z := by simpa only [Y,Holds,Rat.cast_ofScientific] using hz
      have z0 : z∈Ioc (0:ℝ) 1 := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      have L : log (1-(0.990:ℝ))≤-((4.60:ℚ):ℝ) := by
        simpa only [Rat.cast_ofScientific] using log_point010_le
      exact boxCover_sound (δ:=trueDelta) 16 (by norm_num : (0:ℚ)≤4.60) L a b k
        ((by norm_num : (0:ℝ)≤1).trans a0)
        (by norm_num [profileB,Rat.cast_ofScientific]) (by norm_num [profileB,Rat.cast_ofScientific])
        X1 z0 Q0 xq.le (qe.trans hz.1) X0.2 (A0Box_sound HQ EI) HX Hz cert0
    have y0 : y∈Icc (0.990:ℝ) 0.995 := by simpa only [Y,Holds,Rat.cast_ofScientific] using HY
    have U := actual_high_subinterval_min_at_upper
      (α:=indepWeight (profileB.m:ℝ)) (γ:=0.2224) (τ:=(profileB.tau:ℝ))
      (β:=beta/(profileB.m:ℝ)) (η:=(profileB.eta:ℝ)) X1 Q0 M.1 xq.le qe
      (by norm_num) (by norm_num) y0 (fun z hz=>(C z hz).2.1) (fun z hz=>(C z hz).1)
      d0 root (fun z hz=>(C z ⟨hz.1.le,hz.2.le⟩).2.2)
    have WY : weight (A0 q) x y=w := by
      unfold weight
      apply (div_eq_iff (C y y0).1.ne').2
      rw [←Fit]
      ring
    have Efit := exact_weight_entropy_fit (qcoord:=A0 q)
      (sub_ne_zero.mp (C 0.995 (by norm_num : (0.995:ℝ)∈Icc (0.990:ℝ) 0.995)).1.ne')
    have F := FranklV22YZLateS30SmallB080100Y995999LogDy.actual_small_B_995_to_999
      HQ (by exact HX) (by norm_num [Holds,FranklV22YZLateS30SmallB080100Y995999LogDy.Y,Rat.cast_ofScientific]) Efit
    unfold genuinePaidPair at F
    rw [WY] at U
    unfold genuinePaidPair
    rw [atom_expansion_exact,G]
    rw [atom_expansion_exact,G] at F
    exact F.trans_le (add_le_add_left U _)
  · contradiction

end FranklV22YZLateS30SmallB080100Y990995LogDy
#print axioms FranklV22YZLateS30SmallB080100Y990995LogDy.actual_small_B_990_to_995
