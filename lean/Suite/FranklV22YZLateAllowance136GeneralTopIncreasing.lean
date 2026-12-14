import Suite.FranklV22YZLateAllowance136UpperIncreasingJoin

namespace FranklV22YZLateAllowance136GeneralTopIncreasing
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136UpperIncreasingNumerics (derivativeCover topY)
open FranklV22YZLateAllowance136UpperIncreasingJoin (derivativeCover_sound paidPair)
open FranklV22YZLateActualHighEdgeIncreasing (actual_high_original_min_at_left)
open FranklV22YZLateActualPairDerivative (weight gap)
open FranklV22YZLateAtomBox (A0Box A0Box_sound A0_antitone_closed)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (atomicSite twoAtoms atom_expansion_exact)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZEarlyTangent (A0)

def derivativeBandOn (r : Row) (Q X : QInterval) (n : ℕ) : Bool :=
  match rowIntervals r,A0Box Q with
  | some B,some AQ=>derivativeCover r B AQ n X topY
  | _,_=>false

theorem actual_top_rectangle_from_lower_y_boundary (n : ℕ) {r : Row} {Q XB : QInterval} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1)
    (X : x∈Ioc (0:ℝ) 1) (QQ : q∈Ioc (0:ℝ) 1) (xq : x≤q) (qy : q≤0.999)
    (δ0 : 0≤trueDelta) (root : 0≤(r.tau:ℝ)^2-trueDelta*0.09/(r.m:ℝ)^2)
    (HQ : Holds Q q) (HX : Holds XB x) (HY : Holds topY y)
    (H : derivativeBandOn r Q XB n=true)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    paidPair r x 0.999 (weight (A0 q) x 0.999)≤paidPair r x y w := by
  have G : sourceΓ=0.2224 := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  unfold derivativeBandOn at H
  split at H
  · next B E BI EI =>
    obtain ⟨a,b,k,d,c⟩ := rowIntervals_actual_sound r M BI
    have C (z : ℝ) (Z : z∈Icc (0.999:ℝ) 1) := by
      have HZ : Holds topY z := by simpa only [topY,Holds,Rat.cast_ofScientific,Rat.cast_one] using Z
      have Zp : z∈Ioc (0:ℝ) 1 := ⟨by linarith only [Z.1],Z.2⟩
      exact derivativeCover_sound n a b k d Z.1 X Zp QQ xq (qy.trans Z.1)
        (A0Box_sound HQ EI) HX HZ H
    have Y : y∈Icc (0.999:ℝ) 1 := by
      simpa only [topY,Holds,Rat.cast_ofScientific,Rat.cast_one] using HY
    have B := actual_high_original_min_at_left (α:=indepWeight (r.m:ℝ)) (γ:=0.2224)
      (τ:=(r.tau:ℝ)) (β:=beta/(r.m:ℝ)) (η:=(r.eta:ℝ)) X QQ M.1 xq qy
        (by norm_num) Y (fun z Z=>(C z Z).2.1) (fun z Z=>(C z Z).1) δ0 root
        (fun z Z=>(C z ⟨Z.1.le,Z.2.le⟩).2.2)
    have W : weight (A0 q) x y=w := by
      unfold weight
      apply (div_eq_iff (C y Y).1.ne').2
      rw [←Fit]
      ring
    rw [W] at B
    unfold paidPair
    rw [atom_expansion_exact,atom_expansion_exact,G]
    exact add_le_add_left B _
  · contradiction

end FranklV22YZLateAllowance136GeneralTopIncreasing
#print axioms FranklV22YZLateAllowance136GeneralTopIncreasing.actual_top_rectangle_from_lower_y_boundary
