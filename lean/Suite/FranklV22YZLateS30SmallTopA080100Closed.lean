import Suite.FranklV22YZLateS30SmallTopA080100Numerics
import Suite.FranklV22YZLateAllowance136WholeSmallRate
import Suite.FranklV22YZLateAllowance136TailCoverage

namespace FranklV22YZLateS30SmallTopALeftNumerics
open Real Set FranklV22YZIntervals FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAtomBox (A0Box A0Box_sound A0_antitone_closed)
open FranklV22YZLateAllowance136HighEdgeNumerics (highEdge highDerivativeCover)
open FranklV22YZLateAllowance136HighEdgeJoin (highDerivativeCover_sound)
open FranklV22YZLateAllowance136HighEndpointCover (scoreAtOne endpointBand endpointBand_sound)
open FranklV22YZLateActualHighEdgeMonotone
open FranklV22YZLateActualPairDerivative (weight gap)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (atomicSite twoAtoms atom_expansion_exact)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ bitEntropy_eq_bin)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZEarlyTangent (A0)

private theorem native_A_coarse : coarseRowCheck profileA=true :=
  FranklV22YZLateAllowance136WholeSmallRate.native_A_coarse

theorem reduction_to_y_one (n : ℕ)
    {r : Row} {Q XB : QInterval} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1)
    (X : x∈Ioc (0:ℝ) 1) (x1 : x<1) (QQ : q∈Ioc (0:ℝ) 1) (xq : x≤q) (qy : q≤0.999)
    (α0 : 0 ≤ indepWeight (r.m:ℝ)) (η0 : 0≤(r.eta:ℝ)) (τ0 : 0<(r.tau:ℝ))
    (δ0 : 0≤trueDelta) (root : 0≤(r.tau:ℝ)^2-trueDelta*0.09/(r.m:ℝ)^2)
    (HQ : Holds Q q) (HX : Holds XB x) (HY : Holds highEdge y)
    (H : highDerivativeBandOn r Q XB n=true)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    scoreAtOne r x (weight (A0 q) x 1)≤
      twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
        (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
        (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w := by
  have G : sourceΓ=0.2224 := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  unfold highDerivativeBandOn at H
  split at H
  · next B E BI EI =>
    obtain ⟨a,b,k,d,c⟩ := rowIntervals_actual_sound r M BI
    have C (z : ℝ) (Z : z∈Icc (0.999:ℝ) 1) := by
      have HZ : Holds highEdge z := by
        simpa only [highEdge,Holds,Rat.cast_ofScientific,Rat.cast_one] using Z
      have Zp : z∈Ioc (0:ℝ) 1 := ⟨by linarith only [Z.1],Z.2⟩
      exact highDerivativeCover_sound (δ:=trueDelta) n a b k α0 η0 τ0 X Zp QQ xq
        (qy.trans Z.1) x1 (A0Box_sound HQ EI) HX HZ H
    have Y : y∈Icc (0.999:ℝ) 1 := by
      simpa only [highEdge,Holds,Rat.cast_ofScientific,Rat.cast_one] using HY
    have B := actual_high_original_min_at_one (α:=indepWeight (r.m:ℝ)) (γ:=0.2224)
      (τ:=(r.tau:ℝ)) (β:=beta/(r.m:ℝ)) (η:=(r.eta:ℝ)) X QQ M.1 xq qy
        (by norm_num) Y (fun z Z=>(C z Z).2.1) (fun z Z=>(C z Z).1) δ0 root
        (fun z Z=>(C z ⟨Z.1.le,Z.2.le⟩).2.2)
    have W : weight (A0 q) x y=w := by
      unfold weight
      apply (div_eq_iff (C y Y).1.ne').2
      rw [←Fit]
      ring
    rw [W] at B
    unfold scoreAtOne
    rw [atom_expansion_exact,atom_expansion_exact,G]
    exact add_le_add_left B _
  · contradiction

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


theorem actual_small_A_closed_high_tail {q x y w : ℝ}
    (HQ : Holds qBandA q) (HX : Holds xTop x) (HY : Holds highEdge y)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0:ℝ)<twoAtoms (indepWeight (profileA.m:ℝ)) sourceΓ (profileA.m:ℝ) trueK
      (profileA.tau:ℝ) trueDelta (beta/(profileA.m:ℝ)) (profileA.eta:ℝ)
      (offset profileA.allowance (profileA.m:ℝ)/(profileA.m:ℝ)^2) x y w := by
  have X := HX
  have Q := HQ
  norm_num [Holds,xTop,qBandA,Rat.cast_ofScientific] at X Q
  have x1 : x∈Ioo (0:ℝ) 1 := ⟨by linarith [X.1],by linarith [X.2]⟩
  have q1 : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have xq : x≤q := by linarith [X.2,Q.1]
  have qy : q≤0.999 := by linarith [Q.2]
  have M : (profileA.m:ℝ)∈Ioo 0 1 := by norm_num [profileA,Rat.cast_ofScientific]
  obtain ⟨a0,_,_,_,_,_,d0,d1⟩ := coarseRowCheck_sound M native_A_coarse
  have root : 0≤(profileA.tau:ℝ)^2-trueDelta*0.09/(profileA.m:ℝ)^2 := by
    norm_num [profileA,Rat.cast_ofScientific]
    linarith only [d1]
  obtain ⟨W,E⟩ := weight_one_valid x1 q1 xq
  have L := endpointBand_sound 12 M ((by norm_num : (0:ℝ)≤1).trans a0) HQ HX
    ⟨x1.1,x1.2.le⟩ W E endpoint_one_witness
  have U := reduction_to_y_one 12 M
    ⟨x1.1,x1.2.le⟩ x1.2 ⟨q1.1,q1.2.le⟩ xq qy ((by norm_num : (0:ℝ)≤1).trans a0)
    (by norm_num [profileA,Rat.cast_ofScientific]) (by norm_num [profileA,Rat.cast_ofScientific])
    d0 root HQ HX HY decreasing_witness Fit
  simpa only [Rat.cast_zero] using L.trans_le U


end FranklV22YZLateS30SmallTopALeftNumerics
#print axioms FranklV22YZLateS30SmallTopALeftNumerics.actual_small_A_closed_high_tail

