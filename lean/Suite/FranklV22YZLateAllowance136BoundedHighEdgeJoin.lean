import Suite.FranklV22YZLateAllowance136BoundedHighEdge
import Suite.FranklV22YZLateActualHighEndpointModulus
import Suite.FranklV22YZLateAllowance136HighEndpointCover
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZLateAllowance136BoundedHighEdgeJoin
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136HighEdgeNumerics (highEdge)
open FranklV22YZLateAllowance136BoundedHighEdge (boundedDerivativeCheck boundedDerivativeCheck_sound)
open FranklV22YZLateActualHighEdgeMonotone
open FranklV22YZLateActualHighEndpointModulus (actual_high_original_with_endpoint_loss)
open FranklV22YZLateEndpointModulus (primitive primitive_closed_top_le)
open FranklV22YZLateActualPairDerivative (weight gap)
open FranklV22YZLateAllowance136HighEndpointCover (scoreAtOne endpointBand endpointBand_sound)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (atomicSite twoAtoms atom_expansion_exact)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyDirectedFull (left right box_cases)

def boundedDerivativeCover (r : Row) (B : RowI) (AQ Y : QInterval) (ell upperR : ℚ) : ℕ→QInterval→Bool
  | 0,X=>boundedDerivativeCheck r B AQ X Y ell upperR
  | n+1,X=>boundedDerivativeCheck r B AQ X Y ell upperR ||
      (boundedDerivativeCover r B AQ Y ell upperR n (left X) && boundedDerivativeCover r B AQ Y ell upperR n (right X))

def boundedDerivativeBand (r : Row) (Q X : QInterval) (ell upperR : ℚ) (n : ℕ) : Bool :=
  match rowIntervals r,fastA0Box Q with
  | some B,some AQ=>boundedDerivativeCover r B AQ highEdge ell upperR n X
  | _,_=>false

theorem boundedDerivativeCover_sound (n : ℕ) {r : Row} {B : RowI} {AQ X Y : QInterval} {ell upperR : ℚ}
    {α β k δ q x y : ℝ}
    (a : Holds B.nA α) (b : Holds B.nB β) (kI : Holds B.nK k) (dI : Holds B.nD δ)
    (α0 : 0≤α) (η0 : 0≤(r.eta:ℝ)) (τ0 : 0<(r.tau:ℝ))
    (xQ : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (qQ : q∈Ioc (0:ℝ) 1)
    (xy1 : x≤q) (xy2 : q≤y) (x1 : x<1)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (H : boundedDerivativeCover r B AQ Y ell upperR n X=true) :
    let m : ℝ := (r.m:ℝ)
    let τ : ℝ := (r.tau:ℝ)
    let η : ℝ := (r.eta:ℝ)
    let Fx := atomicSite α 0.2224 m k τ δ β η x
    0<A0 x-A0 y ∧ A0 (y*y)≤k ∧
      -(ell:ℝ)≤leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y ∧
        boundedRest α 0.2224 m k τ β η x (A0 q) y≤(upperR:ℝ) := by
  induction n generalizing X with
  | zero=>exact boundedDerivativeCheck_sound a b kI dI α0 η0 τ0 xQ Y0 qQ xy1 xy2 x1 HQ HX HY H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with L|R
    · exact boundedDerivativeCheck_sound a b kI dI α0 η0 τ0 xQ Y0 qQ xy1 xy2 x1 HQ HX HY L
    · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
      rcases box_cases HX with P|P
      · exact ih P T
      · exact ih P U

theorem actual_high_collar_at_most_endpoint_modulus (n : ℕ)
    {r : Row} {Q XB : QInterval} {q x y w : ℝ} {ell upperR : ℚ}
    (M : (r.m:ℝ)∈Ioo 0 1)
    (X : x∈Ioc (0:ℝ) 1) (x1 : x<1) (QQ : q∈Ioc (0:ℝ) 1) (xq : x≤q) (qy : q≤0.999)
    (α0 : 0 ≤ indepWeight (r.m:ℝ)) (η0 : 0≤(r.eta:ℝ)) (τ0 : 0<(r.tau:ℝ))
    (δ0 : 0≤trueDelta) (root : 0≤(r.tau:ℝ)^2-trueDelta*0.09/(r.m:ℝ)^2)
    (HQ : Holds Q q) (HX : Holds XB x) (HY : Holds highEdge y)
    (L0 : 0≤(ell:ℝ)) (R0 : 0≤(upperR:ℝ))
    (H : boundedDerivativeBand r Q XB ell upperR n=true)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    scoreAtOne r x (weight (A0 q) x 1)-(0.008:ℝ)*(ell:ℝ)-(0.001:ℝ)*(upperR:ℝ)≤
      twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
        (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
        (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w := by
  have G : sourceΓ=0.2224 := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  unfold boundedDerivativeBand at H
  split at H
  · next B E BI EI =>
    obtain ⟨a,b,k,d,c⟩ := rowIntervals_actual_sound r M BI
    have C (z : ℝ) (Z : z∈Icc (0.999:ℝ) 1) := by
      have HZ : Holds highEdge z := by
        simpa only [highEdge,Holds,Rat.cast_ofScientific,Rat.cast_one] using Z
      have Zp : z∈Ioc (0:ℝ) 1 := ⟨by linarith only [Z.1],Z.2⟩
      exact boundedDerivativeCover_sound (δ:=trueDelta) n a b k d α0 η0 τ0 X Zp QQ xq
        (qy.trans Z.1) x1 (fastA0Box_sound HQ EI) HX HZ H
    have Y : y∈Icc (0.999:ℝ) 1 := by
      simpa only [highEdge,Holds,Rat.cast_ofScientific,Rat.cast_one] using HY
    have B := actual_high_original_with_endpoint_loss (α:=indepWeight (r.m:ℝ)) (γ:=0.2224)
      (τ:=(r.tau:ℝ)) (β:=beta/(r.m:ℝ)) (η:=(r.eta:ℝ)) X QQ M.1 xq qy
        (by norm_num) Y (fun z Z=>(C z Z).2.1) (fun z Z=>(C z Z).1) δ0 root L0 R0
        (fun z Z=>(C z ⟨Z.1.le,Z.2.le⟩).2.2)
    have W : weight (A0 q) x y=w := by
      unfold weight
      apply (div_eq_iff (C y Y).1.ne').2
      rw [←Fit]
      ring
    rw [W] at B
    unfold scoreAtOne
    rw [atom_expansion_exact,atom_expansion_exact,G]
    have H1 := mul_le_mul_of_nonneg_right (primitive_closed_top_le Y) L0
    have H2 := mul_le_mul_of_nonneg_right (show 1-y≤(0.001:ℝ) by linarith [Y.1]) R0
    unfold gap at B
    nlinarith only [B,H1,H2]
  · contradiction

end FranklV22YZLateAllowance136BoundedHighEdgeJoin
#print axioms FranklV22YZLateAllowance136BoundedHighEdgeJoin.actual_high_collar_at_most_endpoint_modulus

