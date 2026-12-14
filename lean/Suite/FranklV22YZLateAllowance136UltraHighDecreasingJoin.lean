import Suite.FranklV22YZLateAllowance136UltraHighDecreasing
import Suite.FranklV22YZLateAllowance136HighEndpointCover
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZLateAllowance136UltraHighDecreasingJoin
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136UltraHighDecreasing (ultraHighEdge preciseDerivativeCheck preciseDerivativeCheck_sound)
open FranklV22YZLateActualHighEdgeMonotone
open FranklV22YZLateActualPairDerivative (weight gap)
open FranklV22YZLateAllowance136HighEndpointCover (scoreAtOne endpointBand endpointBand_sound)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (atomicSite twoAtoms atom_expansion_exact)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyDirectedFull (left right box_cases)

def preciseDerivativeCover (r : Row) (B : RowI) (AQ Y : QInterval) : ℕ→QInterval→Bool
  | 0,X=>preciseDerivativeCheck r B AQ X Y
  | n+1,X=>preciseDerivativeCheck r B AQ X Y ||
      (preciseDerivativeCover r B AQ Y n (left X) && preciseDerivativeCover r B AQ Y n (right X))

def preciseDerivativeBand (r : Row) (Q X : QInterval) (n : ℕ) : Bool :=
  match rowIntervals r,fastA0Box Q with
  | some B,some AQ=>preciseDerivativeCover r B AQ ultraHighEdge n X
  | _,_=>false

theorem preciseDerivativeCover_sound (n : ℕ) {r : Row} {B : RowI} {AQ X Y : QInterval}
    {α β k δ q x y : ℝ}
    (a : Holds B.nA α) (b : Holds B.nB β) (kI : Holds B.nK k) (dI : Holds B.nD δ)
    (α0 : 0≤α) (η0 : 0≤(r.eta:ℝ)) (τ0 : 0<(r.tau:ℝ))
    (xQ : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (qQ : q∈Ioc (0:ℝ) 1)
    (xy1 : x≤q) (xy2 : q≤y) (x1 : x<1)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (H : preciseDerivativeCover r B AQ Y n X=true) :
    let m : ℝ := (r.m:ℝ)
    let τ : ℝ := (r.tau:ℝ)
    let η : ℝ := (r.eta:ℝ)
    let Fx := atomicSite α 0.2224 m k τ δ β η x
    0<A0 x-A0 y ∧ A0 (y*y)≤k ∧
      0≤leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y ∧
      leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y*log (1-0.9999)+
        boundedRest α 0.2224 m k τ β η x (A0 q) y≤0 := by
  induction n generalizing X with
  | zero=>exact preciseDerivativeCheck_sound a b kI dI α0 η0 τ0 xQ Y0 qQ xy1 xy2 x1 HQ HX HY H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with L|R
    · exact preciseDerivativeCheck_sound a b kI dI α0 η0 τ0 xQ Y0 qQ xy1 xy2 x1 HQ HX HY L
    · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
      rcases box_cases HX with P|P
      · exact ih P T
      · exact ih P U

theorem actual_precise_high_collar_reduces_to_y_one (n : ℕ)
    {r : Row} {Q XB : QInterval} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1)
    (X : x∈Ioc (0:ℝ) 1) (x1 : x<1) (QQ : q∈Ioc (0:ℝ) 1) (xq : x≤q) (qy : q≤0.9999)
    (α0 : 0 ≤ indepWeight (r.m:ℝ)) (η0 : 0≤(r.eta:ℝ)) (τ0 : 0<(r.tau:ℝ))
    (δ0 : 0≤trueDelta) (root : 0≤(r.tau:ℝ)^2-trueDelta*0.09/(r.m:ℝ)^2)
    (HQ : Holds Q q) (HX : Holds XB x) (HY : Holds ultraHighEdge y)
    (H : preciseDerivativeBand r Q XB n=true)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    scoreAtOne r x (weight (A0 q) x 1)≤
      twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
        (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
        (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w := by
  have G : sourceΓ=0.2224 := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  unfold preciseDerivativeBand at H
  split at H
  · next B E BI EI =>
    obtain ⟨a,b,k,d,c⟩ := rowIntervals_actual_sound r M BI
    have C (z : ℝ) (Z : z∈Icc (0.9999:ℝ) 1) := by
      have HZ : Holds ultraHighEdge z := by
        simpa only [ultraHighEdge,Holds,Rat.cast_ofScientific,Rat.cast_one] using Z
      have Zp : z∈Ioc (0:ℝ) 1 := ⟨by linarith only [Z.1],Z.2⟩
      exact preciseDerivativeCover_sound (δ:=trueDelta) n a b k d α0 η0 τ0 X Zp QQ xq
        (qy.trans Z.1) x1 (fastA0Box_sound HQ EI) HX HZ H
    have Y : y∈Icc (0.9999:ℝ) 1 := by
      simpa only [ultraHighEdge,Holds,Rat.cast_ofScientific,Rat.cast_one] using HY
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

end FranklV22YZLateAllowance136UltraHighDecreasingJoin
#print axioms FranklV22YZLateAllowance136UltraHighDecreasingJoin.actual_precise_high_collar_reduces_to_y_one
