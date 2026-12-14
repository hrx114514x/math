import Suite.FranklV22YZLateAllowance136ExtendedTailCoverage
import Suite.FranklV22YZLateAllowance136SharperSmallRate80
import Suite.FranklV22YZLateAllowance136TailCoverage
import Suite.FranklV22YZLateOuterMeanTransport
import Suite.FranklV22YZLateFirstOuterFourRateNative

namespace FranklV22YZLateAllowance136SharperTail80Coverage
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAtomBox (A0Box A0Box_sound A0_antitone_closed atomSiteLower_sound)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136SharperSmallRate80 (cutoff actual_extended_small_rate_affine_bound)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateAllowance136ExtendedTailNative
open FranklV22YZEarlyDirectedFull (left right box_cases)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (atomicSite twoAtoms)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta kI)
open FranklV22YZLateFirstOuterCompact (gammaI)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZEarlyTangent (A0)

open FranklV22YZLateAllowance136ExtendedTailCoverage (actual_checked_tail_one_dim actual_tail_upper_coords_sound)

theorem actual_checked_whole_extended_small_rate {r : Row} {Y : QInterval} {qh : ℚ} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (Q : q∈Ioc (0:ℝ) 1) (YY : y∈Ioc (0:ℝ) 1)
    (Qh : (qh:ℝ)∈Ioc (0:ℝ) 1) (Q0 : q≤(qh:ℝ)) (BY : q≤y) (HY : Holds Y y)
    (X : x∈Ioo (0:ℝ) 1) (xd : x≤cutoff) (Ylo : 0.85≤y)
    (W : w∈Icc (0:ℝ) 1) (fit : w*A0 x+(1-w)*A0 y=A0 q)
    (Mlo : 0.622≤(r.m:ℝ)) (Mhi : (r.m:ℝ)≤0.625) (Tlo : 0.548≤(r.tau:ℝ)) (Thi : (r.tau:ℝ)≤0.592)
    (Hlo : 0.002≤(r.eta:ℝ)) (Hhi : (r.eta:ℝ)≤0.006)
    (HC : coarseRowCheck r=true) (H0 : upperYCoord=true) (HR : tailPhysical r qh 0.001 11 Y=true) :
    (0.001:ℝ)<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
      (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
      (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w := by
  obtain ⟨a0,a1,b0,b1,k0,k1,d0,d1⟩ := coarseRowCheck_sound M HC
  have s0 := actual_tail_upper_coords_sound H0
  have KL : (0.48:ℝ)≤trueK := (by norm_num [kI,Rat.cast_ofScientific] : (0.48:ℝ)≤(kI.lo:ℝ)).trans
    FranklV22YZLateFirstOuterFourRateNative.actual_clock_closed_coefficient_intervals.2.2.1.1
  have E := actual_checked_tail_one_dim 11 M Q YY Qh Q0 BY HY HR
  have U := actual_extended_small_rate_affine_bound (extra:=offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) a0 a1 b0 b1 KL k1 d0 d1
    Mlo Mhi Tlo Thi Hlo Hhi X xd YY Q BY Ylo W fit s0
  simpa only [Rat.cast_ofScientific] using E.trans_le U

end FranklV22YZLateAllowance136SharperTail80Coverage
#print axioms FranklV22YZLateAllowance136SharperTail80Coverage.actual_checked_whole_extended_small_rate

