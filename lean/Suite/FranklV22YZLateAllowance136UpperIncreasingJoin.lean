import Suite.FranklV22YZLateAllowance136UpperIncreasingNumerics
import Suite.FranklV22YZLateAllowance136UpperIncreasingSound
import Suite.FranklV22YZLateActualHighEdgeIncreasing
import Suite.FranklV22YZLateAllowance136TailCoverage
import Suite.FranklV22YZLateActualFitWindowEndpoint

namespace FranklV22YZLateAllowance136UpperIncreasingJoin
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136ActualMiddleCompact (midX)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136UpperIncreasingNumerics
open FranklV22YZLateAllowance136UpperIncreasingSound (derivativeCell_sound)
open FranklV22YZLateActualHighEdgeIncreasing (actual_high_original_min_at_left)
open FranklV22YZLateActualHighEdgeMonotone (leadCoeff boundedRest)
open FranklV22YZLateActualPairDerivative (weight gap)
open FranklV22YZLateAtomBox (A0Box A0Box_sound A0_antitone_closed)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (atomicSite twoAtoms atom_expansion_exact)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyDirectedFull (box_cases)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateActualFitWindowEndpoint (actual_A0_strict_closed)

theorem derivativeCover_sound (n : ℕ) {r : Row} {B : RowI} {AQ X Y : QInterval}
    {α β k δ q x y : ℝ}
    (a : Holds B.nA α) (b : Holds B.nB β) (kI : Holds B.nK k)
    (d : Holds B.nD δ) (YL : 0.999≤y)
    (xQ : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (qQ : q∈Ioc (0:ℝ) 1)
    (xy1 : x≤q) (xy2 : q≤y)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (H : derivativeCover r B AQ n X Y=true) :
    let m : ℝ := (r.m:ℝ)
    let τ : ℝ := (r.tau:ℝ)
    let η : ℝ := (r.eta:ℝ)
    let Fx := atomicSite α 0.2224 m k τ δ β η x
    0<A0 x-A0 y ∧ A0 (y*y)≤k ∧
      leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y≤0 ∧
      0≤leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y*log (1-0.999)+
        boundedRest α 0.2224 m k τ β η x (A0 q) y := by
  induction n generalizing X Y with
  | zero=>exact derivativeCell_sound a b kI d YL xQ Y0 qQ xy1 xy2 HQ HX HY H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with L|R
    · exact derivativeCell_sound a b kI d YL xQ Y0 qQ xy1 xy2 HQ HX HY L
    · split at R
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
        rcases box_cases HX with P|P
        · exact ih P HY T
        · exact ih P HY U
      · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
        rcases box_cases HY with P|P
        · exact ih HX P T
        · exact ih HX P U

noncomputable def paidPair (r : Row) (x y w : ℝ) :=
  twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
    (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
    (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w

theorem actual_top_collar_from_lower_y_boundary (n : ℕ) {r : Row} {Q : QInterval} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1)
    (X : x∈Ioc (0:ℝ) 1) (QQ : q∈Ioc (0:ℝ) 1) (xq : x≤q) (qy : q≤0.999)
    (δ0 : 0≤trueDelta) (root : 0≤(r.tau:ℝ)^2-trueDelta*0.09/(r.m:ℝ)^2)
    (HQ : Holds Q q) (HX : Holds midX x) (HY : Holds topY y)
    (H : derivativeBand r Q n=true)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    paidPair r x 0.999 (weight (A0 q) x 0.999)≤paidPair r x y w := by
  have G : sourceΓ=0.2224 := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  unfold derivativeBand at H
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

set_option maxRecDepth 12000 in
theorem anchorCell_sound {r : Row} {B : RowI} {Q X : QInterval} {q x w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (I : rowIntervals r=some B) (HQ : Holds Q q) (HX : Holds X x)
    (X0 : x∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (F : w*A0 x+(1-w)*A0 0.999=A0 q) (H : anchorCell r B Q X=true) :
    (0.002:ℝ)<paidPair r x 0.999 w := by
  have RG : pairRow r Q X anchorY=pairRowAt r B Q X anchorY := by
    unfold pairRow
    rw [I] <;> rfl
  have HH : rowCellPositive r Q X anchorY 0.002=true := by
    unfold rowCellPositive
    rw [RG]
    unfold anchorCell at H
    cases E : pairRowAt r B Q X anchorY <;> simpa only [E] using H
  have Y : Holds anchorY (0.999:ℝ) := by
    simpa only [anchorY,Rat.cast_ofScientific] using point_ok (0.999:ℚ)
  simpa only [Rat.cast_ofScientific] using
    paid_actual_from_checked_cell M A HQ HX Y X0 (by norm_num) W F HH

theorem anchorCover_sound (n : ℕ) {r : Row} {B : RowI} {Q X : QInterval} {q x w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (I : rowIntervals r=some B) (HQ : Holds Q q) (HX : Holds X x)
    (X0 : x∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (F : w*A0 x+(1-w)*A0 0.999=A0 q) (H : anchorCover r B Q n X=true) :
    (0.002:ℝ)<paidPair r x 0.999 w := by
  induction n generalizing X with
  | zero=>exact anchorCell_sound M A I HQ HX X0 W F H
  | succ n ih=>
    rcases Bool.or_eq_true_iff.mp H with L|R
    · exact anchorCell_sound M A I HQ HX X0 W F L
    · obtain ⟨U,T⟩ := Bool.and_eq_true_iff.mp R
      rcases box_cases HX with Hx|Hx
      · exact ih Hx U
      · exact ih Hx T

theorem anchorBand_sound {r : Row} {Q : QInterval} {q x w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (HQ : Holds Q q) (HX : Holds midX x) (X0 : x∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (F : w*A0 x+(1-w)*A0 0.999=A0 q) (H : anchorBand r Q=true) :
    (0.002:ℝ)<paidPair r x 0.999 w := by
  unfold anchorBand at H
  split at H
  · next B I=>exact anchorCover_sound 10 M A I HQ HX X0 W F H
  · contradiction

theorem actual_closed_top_collar {r : Row} {Q : QInterval} {q x y w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A : 0 ≤ indepWeight (r.m:ℝ))
    (X : x∈Ioc (0:ℝ) 1) (QQ : q∈Ioc (0:ℝ) 1) (xq : x≤q) (qy : q≤0.999) (xe : x<0.999)
    (δ0 : 0≤trueDelta) (root : 0≤(r.tau:ℝ)^2-trueDelta*0.09/(r.m:ℝ)^2)
    (HQ : Holds Q q) (HX : Holds midX x) (HY : Holds topY y)
    (D : derivativeBand r Q 12=true) (N : anchorBand r Q=true)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.002:ℝ)<paidPair r x y w := by
  have E : (0.999:ℝ)∈Ioc (0:ℝ) 1 := by norm_num
  have P := sub_pos.mpr (actual_A0_strict_closed X E xe)
  let v := weight (A0 q) x 0.999
  have W : v∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr (A0_antitone_closed QQ E qy)) P.le,
    (div_le_one P).2 (sub_le_sub_right (A0_antitone_closed X QQ xq) _)⟩
  have VF : v*A0 x+(1-v)*A0 (0.999:ℝ)=A0 q := by
    have HF := div_mul_cancel₀ (A0 q-A0 (0.999:ℝ)) P.ne'
    change v*(A0 x-A0 (0.999:ℝ))=A0 q-A0 (0.999:ℝ) at HF
    linear_combination HF
  exact (anchorBand_sound M A HQ HX X W VF N).trans_le
    (actual_top_collar_from_lower_y_boundary 12 M X QQ xq qy δ0 root HQ HX HY D Fit)

end FranklV22YZLateAllowance136UpperIncreasingJoin
#print axioms FranklV22YZLateAllowance136UpperIncreasingJoin.actual_closed_top_collar
