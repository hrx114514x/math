import Suite.FranklV22YZLateAllowance136HighEdgeSound
import Suite.FranklV22YZLateFastAtomWitnessUpper
import Suite.FranklV22YZLateFastDirectedCoordinate
import Suite.FranklV22YZLateActualHighEdgeMonotone
import Mathlib.Data.Complex.ExponentialBounds

namespace FranklV22YZLateAllowance136UltraHighDecreasing
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateAtomBox (A0_antitone_closed)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastA0Box_sound fastCoordDerivBox fastCoordDerivBox_sound)
open FranklV22YZLateFastAtomWitnessUpper (atomSiteUpper atomSiteUpper_sound)
open FranklV22YZLateAllowance136HighEdgeSound (constrainedSiteBox_sound log_point001_lt_m689)
open FranklV22YZLateWeightBox (intersectUnit intersectUnit_sound)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136HighEdgeNumerics
open FranklV22YZLateActualPairDerivative (coordDerivative weight gap)
open FranklV22YZLateActualHighEdgeConstrained (constrainedSite)
open FranklV22YZLateActualHighEdgeMonotone (leadCoeff boundedRest)
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZLateTwoRootPrice (twoBranch price_lower)
open FranklV22YZEarlyTangent (A0)

def ultraHighEdge : QInterval := ⟨0.9999,1⟩

theorem log_point0001_lt_m918 : log (1-(0.9999:ℝ))≤ -9.18 := by
  have A : log (1-(0.999:ℝ))=3*log (0.1:ℝ) := by
    rw [show (1-(0.999:ℝ))=(0.1:ℝ)^3 by norm_num,log_pow]
    norm_num
  have B : log (1-(0.9999:ℝ))=4*log (0.1:ℝ) := by
    rw [show (1-(0.9999:ℝ))=(0.1:ℝ)^4 by norm_num,log_pow]
    norm_num
  linarith only [A,B,log_point001_lt_m689]

def preciseDerivativeCheck (r : Row) (B : RowI) (AQ X Y : QInterval) : Bool :=
  match fastA0Box X,fastA0Box Y,fastA0Box (sqI X),fastA0Box (sqI Y),
      fastA0Box (rmul X Y),atomSiteUpper B.nA gammaI (point r.m) B.nK (point r.tau)
      B.nD B.nB (point r.eta) X,fastCoordDerivBox (rmul X Y) with
  | some AX,some AY,some AXX,some AYY,some AXY,some SU,some DY =>
    let D := sub AX AY
    if 0<D.lo ∧ AYY.hi≤B.nK.lo ∧ 0<X.lo ∧ 0<Y.lo ∧ 0<r.m ∧ 0<(sqI Y).lo ∧ 0<(rmul (sqI Y) Y).lo then
      let W := intersectUnit (rdiv (sub AQ AY) D)
      let w := sub oneI W
      let γy := rdiv (rmul gammaI Y) (point r.m)
      let C0 := rdiv (rmul twoI (add (rmul B.nA w) γy)) (rmul (sqI Y) Y)
      let SX := point SU
      let SY := constrainedSiteBox r B Y AY AYY
      let Gap := sub (sub (rmul twoI AXY) AXX) AYY
      let Balance := add (sub SX SY) (rmul (rmul B.nA (sub oneI (rmul twoI W))) Gap)
      let C1 := sub C0 (rdiv (add B.nB (rdiv (point Balance.hi) D)) (sqI Y))
      let R0 := add (rmul C0 (point 0.694))
        (rmul gammaI (sub (rdiv (sub AYY B.nK) (point r.m)) (rdiv (rmul (sqI (point r.tau)) (point r.m)) (sqI Y))))
      let R := add (sub R0 (rdiv (rmul (point r.eta) (point r.m)) (sqI Y)))
        (rmul (rmul (rmul (rmul twoI B.nA) W) X) DY)
      decide (0≤C0.lo ∧ 0≤C1.lo ∧ R.hi-9.18*C1.lo≤0)
    else false
  | _,_,_,_,_,_,_ => false

theorem preciseDerivativeCheck_sound {r : Row} {B : RowI} {AQ X Y : QInterval}
    {α β k δ q x y : ℝ}
    (a : Holds B.nA α) (b : Holds B.nB β) (kI : Holds B.nK k) (dI : Holds B.nD δ)
    (α0 : 0≤α) (η0 : 0≤(r.eta:ℝ)) (τ0 : 0<(r.tau:ℝ))
    (xQ : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (qQ : q∈Ioc (0:ℝ) 1)
    (xy1 : x≤q) (xy2 : q≤y) (x1 : x<1)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (H : preciseDerivativeCheck r B AQ X Y=true) :
    let m : ℝ := (r.m:ℝ)
    let τ : ℝ := (r.tau:ℝ)
    let η : ℝ := (r.eta:ℝ)
    let Fx := atomicSite α 0.2224 m k τ δ β η x
    0<A0 x-A0 y ∧ A0 (y*y)≤k ∧
      0≤leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y ∧
      leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y*log (1-0.9999)+
        boundedRest α 0.2224 m k τ β η x (A0 q) y≤0 := by
  dsimp only
  unfold preciseDerivativeCheck at H
  split at H
  · next AX AY AXX AYY AXY SU DY eX eY eXX eYY eXY eSU eDY =>
    dsimp only at H
    split at H
    · next P =>
      obtain ⟨pd,pk,px,py,pm,py2,py3⟩ := P
      have Ma : (0:ℝ)<(r.m:ℝ) := Rat.cast_pos.mpr pm
      have XA := fastA0Box_sound HX eX
      have YA := fastA0Box_sound HY eY
      have XXA : Holds AXX (A0 (x*x)) := by simpa only [pow_two] using fastA0Box_sound (sqI_ok HX) eXX
      have YYA : Holds AYY (A0 (y*y)) := by simpa only [pow_two] using fastA0Box_sound (sqI_ok HY) eYY
      have XYA := fastA0Box_sound (rmul_ok HX HY) eXY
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
      let SX := point SU
      let SY := constrainedSiteBox r B Y AY AYY
      let Gap := sub (sub (rmul twoI AXY) AXX) AYY
      let balanceI := add (sub SX SY) (rmul (rmul B.nA (sub oneI (rmul twoI W))) Gap)
      let C1box := sub C0box (rdiv (add B.nB (rdiv (point balanceI.hi) (sub AX AY))) (sqI Y))
      let R0 := add (rmul C0box (point 0.694))
        (rmul gammaI (sub (rdiv (sub AYY B.nK) (point r.m))
          (rdiv (rmul (sqI (point r.tau)) (point r.m)) (sqI Y))))
      let Rbox := add (sub R0 (rdiv (rmul (point r.eta) (point r.m)) (sqI Y)))
        (rmul (rmul (rmul (rmul twoI B.nA) W) X) DY)
      have J : 0≤C0box.lo ∧ 0≤C1box.lo ∧ Rbox.hi-9.18*C1box.lo≤0 := of_decide_eq_true H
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
      have SX_ := point_ok SU
      have SY_ := constrainedSiteBox_sound a b kI HY YA YYA py pm
      have GG := sub_ok (sub_ok (rmul_ok I2 XYA) XXA) YYA
      have Bfull := add_ok (sub_ok SX_ SY_) (rmul_ok (rmul_ok a (sub_ok I1 (rmul_ok I2 HW))) GG)
      have SXup := atomSiteUpper_sound a IG (point_ok r.m) kI (point_ok r.tau)
        dI b (point_ok r.eta) HX (by norm_num : (0:ℝ)≤0.2224) eSU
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
      have HR := add_ok (sub_ok (add_ok (rmul_ok C0 (point_ok 0.694))
        (rmul_ok IG (sub_ok (rdiv_ok (sub_ok YYA kI) (point_ok r.m) pm)
          (rdiv_ok (rmul_ok (sqI_ok (point_ok r.tau)) (point_ok r.m)) (sqI_ok HY) py2))))
        (rdiv_ok (rmul_ok (point_ok r.eta) (point_ok r.m)) (sqI_ok HY) py2))
        (rmul_ok (rmul_ok (rmul_ok (rmul_ok I2 a) HW) HX)
          (fastCoordDerivBox_sound (rmul_ok HX HY) eDY))
      have RR : c0*0.694+0.2224*((A0 (y*y)-k)/m-τ^2*m/y^2)-η*m/y^2+
          2*α*w*x*coordDerivative (x*y)≤(Rbox.hi:ℝ) := by
        simpa only [Rat.cast_ofScientific] using HR.2
      have R' : boundedRest α 0.2224 m k τ β η x (A0 q) y≤(Rbox.hi:ℝ) := by
        have H2 := mul_le_mul_of_nonneg_left Log c00
        change c0*log (1+y)+0.2224*((A0 (y*y)-k)/m-τ^2*m/y^2)-η*m/y^2+
          2*α*w*x*coordDerivative (x*y)≤(Rbox.hi:ℝ)
        linarith only [H2,RR]
      have RQ : (Rbox.hi:ℝ)-(9.18:ℝ)*(C1box.lo:ℝ)≤0 := by
        have L : ((Rbox.hi-9.18*C1box.lo:ℚ):ℝ)≤((0:ℚ):ℝ) := Rat.cast_le.mpr J.2.2
        push_cast [Rat.cast_ofScientific] at L
        exact L
      have LC := mul_le_mul_of_nonneg_left log_point0001_lt_m918 c10
      have CC := mul_le_mul_of_nonneg_left c1lo (by norm_num : (0:ℝ)≤9.18)
      refine ⟨dp,kY,c10,?_⟩
      change c1*log (1-(0.9999:ℝ))+boundedRest α 0.2224 m k τ β η x (A0 q) y≤0
      exact (add_le_add LC R').trans (by linarith only [CC,RQ])
    · contradiction
  · contradiction

end FranklV22YZLateAllowance136UltraHighDecreasing
#print axioms FranklV22YZLateAllowance136UltraHighDecreasing.preciseDerivativeCheck_sound
