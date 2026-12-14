import Suite.FranklV22YZLateAllowance136HighEdgeSound
import Suite.FranklV22YZLateActualHighEdgeMonotone
import Mathlib.Data.Complex.ExponentialBounds

namespace FranklV22YZLateHighEdgeLogParam
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateAtomBox (A0Box A0Box_sound A0_antitone_closed)
open FranklV22YZLateWeightBox (intersectUnit intersectUnit_sound)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136HighEdgeNumerics
open FranklV22YZLateAllowance136HighEdgeSound (constrainedSiteBox_sound original_site_le_constrained)
open FranklV22YZLateActualPairDerivative (coordDerivative weight gap)
open FranklV22YZLateActualHighEdgeConstrained (constrainedSite)
open FranklV22YZLateActualHighEdgeMonotone (leadCoeff boundedRest)
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZLateTwoRootPrice (twoBranch price_lower)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyDirectedFull (left right)

def logCheck (r : Row) (B : RowI) (AQ X Y : QInterval) (L : ℚ) : Bool :=
  match A0Box X,A0Box Y,A0Box (sqI X),A0Box (sqI Y),A0Box (rmul X Y) with
  | some AX,some AY,some AXX,some AYY,some AXY =>
    let D := sub AX AY
    if 0<D.lo ∧ AYY.hi≤B.nK.lo ∧ 0<X.lo ∧ 0<Y.lo ∧ 0<r.m ∧ 0<(sqI Y).lo ∧ 0<(rmul (sqI Y) Y).lo then
      let W := intersectUnit (rdiv (sub AQ AY) D)
      let w := sub oneI W
      let γy := rdiv (rmul gammaI Y) (point r.m)
      let C0 := rdiv (rmul twoI (add (rmul B.nA w) γy)) (rmul (sqI Y) Y)
      let SX := constrainedSiteBox r B X AX AXX
      let SY := constrainedSiteBox r B Y AY AYY
      let Gap := sub (sub (rmul twoI AXY) AXX) AYY
      let Balance := add (sub SX SY) (rmul (rmul B.nA (sub oneI (rmul twoI W))) Gap)
      let C1 := sub C0 (rdiv (add B.nB (rdiv (point Balance.hi) D)) (sqI Y))
      let rem := sub (add (rmul C0 (point 0.694))
        (rmul gammaI (sub (rdiv (sub AYY B.nK) (point r.m)) (rdiv (rmul (sqI (point r.tau)) (point r.m)) (sqI Y)))))
        (rdiv (rmul twoI (rmul B.nA W)) Y)
      decide (0≤C0.lo ∧ 0≤C1.lo ∧ rem.hi-L*C1.lo≤0)
    else false
  | _,_,_,_,_=>false

def logCover (r : Row) (B : RowI) (AQ Y : QInterval) (L : ℚ) : ℕ→QInterval→Bool
  | 0,X=>logCheck r B AQ X Y L
  | n+1,X=>logCheck r B AQ X Y L ||
      (logCover r B AQ Y L n (left X) && logCover r B AQ Y L n (right X))

theorem logCheck_sound {r : Row} {B : RowI} {AQ X Y : QInterval}
    {α β k δ q x y e : ℝ} {L : ℚ}
    (L0 : 0≤L) (logBound : log (1-e)≤-(L:ℝ))
    (a : Holds B.nA α) (b : Holds B.nB β) (kI : Holds B.nK k)
    (α0 : 0≤α) (η0 : 0≤(r.eta:ℝ)) (τ0 : 0<(r.tau:ℝ))
    (xQ : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (qQ : q∈Ioc (0:ℝ) 1)
    (xy1 : x≤q) (xy2 : q≤y) (x1 : x<1)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (H : logCheck r B AQ X Y L=true) :
    let m : ℝ := (r.m:ℝ)
    let τ : ℝ := (r.tau:ℝ)
    let η : ℝ := (r.eta:ℝ)
    let Fx := atomicSite α 0.2224 m k τ δ β η x
    0<A0 x-A0 y ∧ A0 (y*y)≤k ∧
      0≤leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y ∧
      leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y*log (1-e)+
        boundedRest α 0.2224 m k τ β η x (A0 q) y≤0 := by
  dsimp only
  unfold logCheck at H
  split at H
  · next AX AY AXX AYY AXY eX eY eXX eYY eXY =>
    dsimp only at H
    split at H
    · next P =>
      obtain ⟨pd,pk,px,py,pm,py2,py3⟩ := P
      have Ma : (0:ℝ)<(r.m:ℝ) := Rat.cast_pos.mpr pm
      have XA := A0Box_sound HX eX
      have YA := A0Box_sound HY eY
      have XXA : Holds AXX (A0 (x*x)) := by simpa only [pow_two] using A0Box_sound (sqI_ok HX) eXX
      have YYA : Holds AYY (A0 (y*y)) := by simpa only [pow_two] using A0Box_sound (sqI_ok HY) eYY
      have XYA := A0Box_sound (rmul_ok HX HY) eXY
      have DK := sub_ok XA YA
      have dp := posH DK pd
      have kY := YYA.2.trans ((Rat.cast_le.mpr pk).trans kI.1)
      let w := weight (A0 q) x y
      have w0 : w∈Icc (0:ℝ) 1 := by
        constructor
        · exact div_nonneg (sub_nonneg.mpr (A0_antitone_closed qQ Y0 xy2)) dp.le
        · exact (div_le_one dp).2 (sub_le_sub_right (A0_antitone_closed xQ qQ xy1) _)
      have HW := intersectUnit_sound (rdiv_ok (sub_ok HQ YA) DK pd) w0
      let m : ℝ := (r.m:ℝ)
      let τ : ℝ := (r.tau:ℝ)
      let η : ℝ := (r.eta:ℝ)
      let W := intersectUnit (rdiv (sub AQ AY) (sub AX AY))
      let C0box := rdiv (rmul twoI (add (rmul B.nA (sub oneI W))
        (rdiv (rmul gammaI Y) (point r.m)))) (rmul (sqI Y) Y)
      let SX := constrainedSiteBox r B X AX AXX
      let SY := constrainedSiteBox r B Y AY AYY
      let Gap := sub (sub (rmul twoI AXY) AXX) AYY
      let balanceI := add (sub SX SY) (rmul (rmul B.nA (sub oneI (rmul twoI W))) Gap)
      let C1box := sub C0box (rdiv (add B.nB (rdiv (point balanceI.hi) (sub AX AY))) (sqI Y))
      let Rbox := sub (add (rmul C0box (point 0.694))
        (rmul gammaI (sub (rdiv (sub AYY B.nK) (point r.m))
          (rdiv (rmul (sqI (point r.tau)) (point r.m)) (sqI Y)))))
        (rdiv (rmul twoI (rmul B.nA W)) Y)
      have J : 0≤C0box.lo ∧ 0≤C1box.lo ∧ Rbox.hi-L*C1box.lo≤0 := of_decide_eq_true H
      have I1 : Holds oneI (1:ℝ) := by simpa only [oneI,Rat.cast_one] using point_ok 1
      have I2 : Holds twoI (2:ℝ) := by simpa only [twoI,Rat.cast_ofNat] using point_ok 2
      have IG : Holds gammaI (0.2224:ℝ) := by
        simpa only [gammaI,Rat.cast_ofScientific] using point_ok (0.2224:ℚ)
      let c0 := 2*(α*(1-w)+0.2224*y/m)/y^3
      have C0 : Holds C0box c0 := by
        have HY3 : Holds (rmul (sqI Y) Y) (y^3) := by
          simpa only [pow_succ] using rmul_ok (sqI_ok HY) HY
        exact rdiv_ok (rmul_ok I2 (add_ok (rmul_ok a (sub_ok I1 HW))
          (rdiv_ok (rmul_ok IG HY) (point_ok r.m) pm))) HY3 py3
      let FY := constrainedSite α 0.2224 m k τ β η y
      let FX := atomicSite α 0.2224 m k τ δ β η x
      have SX_ := constrainedSiteBox_sound a b kI HX XA XXA px pm
      have SY_ := constrainedSiteBox_sound a b kI HY YA YYA py pm
      have GG := sub_ok (sub_ok (rmul_ok I2 XYA) XXA) YYA
      have Bfull := add_ok (sub_ok SX_ SY_) (rmul_ok (rmul_ok a (sub_ok I1 (rmul_ok I2 HW))) GG)
      have SXup := (original_site_le_constrained (α:=α) (β:=β) (δ:=δ) (η:=η) (k:=k)
        Ma xQ.1 τ0 (by norm_num : (0:ℝ)≤0.2224))
      have Bup : FX-FY+α*(1-2*w)*gap x y≤(balanceI.hi:ℝ) := by
        exact (add_le_add_right (sub_le_sub_right SXup FY) _).trans Bfull.2
      have Bgap := (rdiv_ok (point_ok balanceI.hi) DK pd)
      have C1s := sub_ok C0 (rdiv_ok (add_ok b Bgap) (sqI_ok HY) py2)
      let c1 := leadCoeff α 0.2224 m k τ β η x (A0 q) FX y
      have c1lo : (C1box.lo:ℝ)≤c1 := by
        apply C1s.1.trans
        apply sub_le_sub_left
        apply div_le_div_of_nonneg_right _ (sq_nonneg y)
        apply add_le_add_left
        exact div_le_div_of_nonneg_right Bup dp.le
      have c10 := (Rat.cast_nonneg.mpr J.2.1).trans c1lo
      have c00 := (Rat.cast_nonneg.mpr J.1).trans C0.1
      have Log : log (1+y)≤0.694 := by
        have L := log_le_log (by linarith only [Y0.1] : 0<1+y)
          (by linarith only [Y0.2] : 1+y≤2)
        linarith only [L,log_two_lt_d9]
      have R_ := (sub_ok (add_ok (rmul_ok C0 (point_ok 0.694))
        (rmul_ok IG (sub_ok (rdiv_ok (sub_ok YYA kI) (point_ok r.m) pm)
          (rdiv_ok (rmul_ok (sqI_ok (point_ok r.tau)) (point_ok r.m)) (sqI_ok HY) py2))))
        (rdiv_ok (rmul_ok I2 (rmul_ok a HW)) HY py)).2
      have R' : boundedRest α 0.2224 m k τ β η x (A0 q) y≤(Rbox.hi:ℝ) := by
        have XV : 0<x*y := mul_pos xQ.1 Y0.1
        have YV : x*y<1 := (mul_le_of_le_one_right xQ.1.le Y0.2).trans_lt x1
        have Elog : log (1-x*y)≤-(x*y) := by
          linarith only [log_le_sub_one_of_pos (sub_pos.mpr YV)]
        have LZ : coordDerivative (x*y)≤-(x*y)⁻¹ := by
          unfold coordDerivative
          have P := div_le_div_of_nonneg_right Elog (sq_nonneg (x*y))
          have T : -(x*y)/(x*y)^2=-(x*y)⁻¹ := by field_simp [XV.ne'] <;> ring
          rw [T] at P
          exact P
        have H0 := div_nonneg (mul_nonneg η0 Ma.le) (sq_nonneg y)
        have H1 := mul_le_mul_of_nonneg_left LZ
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) α0) w0.1) xQ.1.le)
        have H' : (2*α*w*x)*(-(x*y)⁻¹)=-(2*(α*w)/y) := by
          field_simp [xQ.1.ne',Y0.1.ne'] <;> ring
        rw [H'] at H1
        have H2 := mul_le_mul_of_nonneg_left Log c00
        have RR : c0*0.694+0.2224*((A0 (y*y)-k)/m-τ^2*m/y^2)-(2*(α*w))/y≤(Rbox.hi:ℝ) := by
          simpa only [Rat.cast_ofScientific] using R_
        change c0*log (1+y)+0.2224*((A0 (y*y)-k)/m-τ^2*m/y^2)-η*m/y^2+
          2*α*w*x*coordDerivative (x*y)≤(Rbox.hi:ℝ)
        linarith only [H0,H1,H2,RR]
      have RQ : (Rbox.hi:ℝ)-(L:ℝ)*(C1box.lo:ℝ)≤0 := by
        have LRQ : ((Rbox.hi-L*C1box.lo:ℚ):ℝ)≤((0:ℚ):ℝ) := Rat.cast_le.mpr J.2.2
        push_cast at LRQ
        exact LRQ
      have LC := mul_le_mul_of_nonneg_left logBound c10
      have CC := mul_le_mul_of_nonneg_left c1lo (Rat.cast_nonneg.mpr L0)
      refine ⟨dp,kY,c10,?_⟩
      change c1*log (1-e)+boundedRest α 0.2224 m k τ β η x (A0 q) y≤0
      exact (add_le_add LC R').trans (by linarith only [CC,RQ])
    · contradiction
  · contradiction


theorem logCover_sound (n : ℕ) {r : Row} {B : RowI} {AQ X Y : QInterval}
    {α β k δ q x y e : ℝ} {L : ℚ}
    (L0 : 0≤L) (logBound : log (1-e)≤-(L:ℝ))
    (a : Holds B.nA α) (b : Holds B.nB β) (kI : Holds B.nK k)
    (α0 : 0≤α) (η0 : 0≤(r.eta:ℝ)) (τ0 : 0<(r.tau:ℝ))
    (xQ : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (qQ : q∈Ioc (0:ℝ) 1)
    (xy1 : x≤q) (xy2 : q≤y) (x1 : x<1)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (H : logCover r B AQ Y L n X=true) :
    let m : ℝ := (r.m:ℝ)
    let τ : ℝ := (r.tau:ℝ)
    let η : ℝ := (r.eta:ℝ)
    let Fx := atomicSite α 0.2224 m k τ δ β η x
    0<A0 x-A0 y ∧ A0 (y*y)≤k ∧
      0≤leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y ∧
      leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y*log (1-e)+
        boundedRest α 0.2224 m k τ β η x (A0 q) y≤0 := by
  induction n generalizing X with
  | zero=> exact logCheck_sound L0 logBound a b kI α0 η0 τ0 xQ Y0 qQ xy1 xy2 x1 HQ HX HY H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with T|U
    · exact logCheck_sound L0 logBound a b kI α0 η0 τ0 xQ Y0 qQ xy1 xy2 x1 HQ HX HY T
    · obtain ⟨P,Q⟩ := Bool.and_eq_true_iff.mp U
      rcases FranklV22YZEarlyDirectedFull.box_cases HX with A|A
      · exact ih A P
      · exact ih A Q

end FranklV22YZLateHighEdgeLogParam
#print axioms FranklV22YZLateHighEdgeLogParam.logCheck_sound
