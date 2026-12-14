import Suite.FranklV22YZLateAllowance136BoundedHighEdgeJoin
import Suite.FranklV22YZLateAllowance136EntireHighCollar
import Suite.FranklV22YZLateFastHybridCompactCover

namespace FranklV22YZLateAllowance136EarlyHighAt997
open Real Set FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound)
open FranklV22YZLateAllowance136BoundedHighEdgeJoin (boundedDerivativeCover boundedDerivativeCover_sound)
open FranklV22YZLateAllowance136HighEdgeSound (log_point001_lt_m689)
open FranklV22YZLateActualHighEdgeMonotone
open FranklV22YZLateActualPairDerivative (weight gap)
open FranklV22YZLateAllowance136HighEndpointCover (scoreAtOne)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (atomicSite twoAtoms atom_expansion_exact)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZEarlyTangent (A0)

def collar : QInterval := ⟨0.997,1⟩
def guarded (r : Row) (Q X : QInterval) (d : ℚ) (n : ℕ) : Bool :=
  match rowIntervals r,fastA0Box Q with
  | some B,some AQ=>boundedDerivativeCover r B AQ collar (-d) (4.8*d) n X
  | _,_=>false
theorem log_997 : log (1-(0.997:ℝ))≤ -4.8 := by
  have H : log (3:ℝ) ≤ 3-1 := Real.log_le_sub_one_of_pos (by norm_num)
  have M : log (1-(0.997:ℝ))=log (1-(0.999:ℝ))+log 3 := by
    rw [←Real.log_mul (by norm_num : 1-(0.999:ℝ)≠0) (by norm_num : (3:ℝ)≠0)]
    congr 1
    norm_num
  linarith only [H,M,log_point001_lt_m689]

theorem actual_reduces_to_one (n : ℕ)
    {r : Row} {Q XB : QInterval} {q x y w : ℝ} {d : ℚ}
    (M : (r.m:ℝ)∈Ioo 0 1)
    (X : x∈Ioc (0:ℝ) 1) (x1 : x<1) (QQ : q∈Ioc (0:ℝ) 1) (xq : x≤q) (qy : q≤0.997)
    (α0 : 0 ≤ indepWeight (r.m:ℝ)) (η0 : 0≤(r.eta:ℝ)) (τ0 : 0<(r.tau:ℝ))
    (δ0 : 0≤trueDelta) (root : 0≤(r.tau:ℝ)^2-trueDelta*0.09/(r.m:ℝ)^2)
    (HQ : Holds Q q) (HX : Holds XB x) (HY : Holds collar y)
    (D0 : 0≤(d:ℝ)) (H : guarded r Q XB d n=true)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    scoreAtOne r x (weight (A0 q) x 1)≤
      twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
        (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
        (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w := by
  have G : sourceΓ=0.2224 := by norm_num [sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  unfold guarded at H
  split at H
  · next B E BI EI =>
    obtain ⟨a,b,k,d0,c⟩ := rowIntervals_actual_sound r M BI
    have C (z : ℝ) (Z : z∈Icc (0.997:ℝ) 1) := by
      have HZ : Holds collar z := by simpa only [collar,Holds,Rat.cast_ofScientific,Rat.cast_one] using Z
      have Zp : z∈Ioc (0:ℝ) 1 := ⟨by linarith only [Z.1],Z.2⟩
      exact boundedDerivativeCover_sound (δ:=trueDelta) n a b k d0 α0 η0 τ0 X Zp QQ xq
        (qy.trans Z.1) x1 (fastA0Box_sound HQ EI) HX HZ H
    have Y : y∈Icc (0.997:ℝ) 1 := by
      simpa only [collar,Holds,Rat.cast_ofScientific,Rat.cast_one] using HY
    have B := actual_high_original_min_at_one (α:=indepWeight (r.m:ℝ)) (γ:=0.2224)
      (τ:=(r.tau:ℝ)) (β:=beta/(r.m:ℝ)) (η:=(r.eta:ℝ)) X QQ M.1 xq qy
      (by norm_num) Y (fun z Z=>(C z Z).2.1) (fun z Z=>(C z Z).1) δ0 root
      (fun z Z=>by
        obtain ⟨_,_,L,R⟩ := C z ⟨Z.1.le,Z.2.le⟩
        push_cast at L
        simp only [neg_neg] at L
        have L0 := D0.trans L
        have L1 := mul_le_mul_of_nonneg_left log_997 L0
        have L2 := mul_le_mul_of_nonpos_right L (by norm_num : (-4.8:ℝ)≤0)
        push_cast at R
        norm_num [Rat.cast_ofScientific] at R
        exact ⟨L0,by linarith only [L1,L2,R]⟩)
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
end FranklV22YZLateAllowance136EarlyHighAt997
#print axioms FranklV22YZLateAllowance136EarlyHighAt997.actual_reduces_to_one

