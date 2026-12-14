import Suite.FranklV22YZLateAllowance136BoundedHighEdgeJoin
import Suite.FranklV22YZLateAllowance136EntireHighCollar
import Suite.FranklV22YZLateFastHybridCompactCover

namespace FranklV22YZLateAllowance136EarlyHighSplit997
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
def guardY (r : Row) (B : RowI) (AQ X : QInterval) (d : ℚ) (n : ℕ) :
    ℕ→QInterval→Bool
  | 0,Y=>boundedDerivativeCover r B AQ Y (-d) (5.5*d) n X
  | t+1,Y=>boundedDerivativeCover r B AQ Y (-d) (5.5*d) n X ||
    (guardY r B AQ X d n t (FranklV22YZEarlyDirectedFull.left Y) &&
      guardY r B AQ X d n t (FranklV22YZEarlyDirectedFull.right Y))

def guarded (r : Row) (Q X : QInterval) (d : ℚ) (n : ℕ) : Bool :=
  match rowIntervals r,fastA0Box Q with
  | some B,some AQ=>guardY r B AQ X d n 4 collar
  | _,_=>false
theorem guardY_sound (t n : ℕ) {r : Row} {B : RowI} {AQ X Y : QInterval} {d : ℚ}
    {α β k δ q x y : ℝ}
    (a : Holds B.nA α) (b : Holds B.nB β) (kI : Holds B.nK k) (dI : Holds B.nD δ)
    (α0 : 0≤α) (η0 : 0≤(r.eta:ℝ)) (τ0 : 0<(r.tau:ℝ))
    (xQ : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (qQ : q∈Ioc (0:ℝ) 1)
    (xy1 : x≤q) (xy2 : q≤y) (x1 : x<1)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (H : guardY r B AQ X d n t Y=true) :
    let m : ℝ := (r.m:ℝ)
    let τ : ℝ := (r.tau:ℝ)
    let η : ℝ := (r.eta:ℝ)
    let Fx := atomicSite α 0.2224 m k τ δ β η x
    0<A0 x-A0 y ∧ A0 (y*y)≤k ∧
      -((-d:ℚ):ℝ)≤leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y ∧
        boundedRest α 0.2224 m k τ β η x (A0 q) y≤((5.5*d:ℚ):ℝ) := by
  induction t generalizing Y with
  | zero=>exact boundedDerivativeCover_sound n a b kI dI α0 η0 τ0 xQ Y0 qQ xy1 xy2 x1 HQ HX HY H
  | succ t ih =>
    rw [guardY] at H
    rcases Bool.or_eq_true_iff.mp H with L|R
    · exact boundedDerivativeCover_sound n a b kI dI α0 η0 τ0 xQ Y0 qQ xy1 xy2 x1 HQ HX HY L
    · obtain ⟨P,T⟩ := Bool.and_eq_true_iff.mp R
      rcases FranklV22YZEarlyDirectedFull.box_cases HY with U|V
      · exact ih U P
      · exact ih V T

theorem log_997 : log (1-(0.997:ℝ))≤ -5.5 := by
  have L3 : log (3:ℝ) ≤ log (2*2:ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (2:ℝ)≠0)] at L3
  have H : log (3:ℝ)≤1.388 := by linarith only [L3,Real.log_two_lt_d9]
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
      exact guardY_sound (δ:=trueDelta) 4 n a b k d0 α0 η0 τ0 X Zp QQ xq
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
        have L2 := mul_le_mul_of_nonpos_right L (by norm_num : (-5.5:ℝ)≤0)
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
end FranklV22YZLateAllowance136EarlyHighSplit997
#print axioms FranklV22YZLateAllowance136EarlyHighSplit997.actual_reduces_to_one

