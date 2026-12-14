import Suite.FranklV22YZLateAllowance136HighEdgeNumerics
import Suite.FranklV22YZLateActualHighEdgeMonotone
import Mathlib.Data.Complex.ExponentialBounds

namespace FranklV22YZLateAllowance136HighEdgeSound
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateAtomBox (A0Box A0Box_sound A0_antitone_closed)
open FranklV22YZLateWeightBox (intersectUnit intersectUnit_sound)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136HighEdgeNumerics
open FranklV22YZLateActualPairDerivative (coordDerivative weight gap)
open FranklV22YZLateActualHighEdgeConstrained (constrainedSite)
open FranklV22YZLateActualHighEdgeMonotone (leadCoeff boundedRest)
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZLateTwoRootPrice (twoBranch price_lower)
open FranklV22YZEarlyTangent (A0)

theorem original_site_le_constrained {α γ m k τ δ β η x : ℝ}
    (M : 0<m) (X : 0<x) (T : 0<τ) (G : 0≤γ) :
    atomicSite α γ m k τ δ β η x≤constrainedSite α γ m k τ β η x := by
  have U := div_pos X M
  have E : τ^2/(x/m)=τ^2*m/x := by field_simp [M.ne',X.ne'] <;> ring
  have W : twoBranch (x/m) (A0 (x*x)-k) τ 0.09 δ m ≤ (x/m)*(A0 (x*x)-k)+τ^2*m/x := by
    unfold twoBranch
    rw [←E]
    exact (min_le_left _ _).trans (price_lower (D:=A0 (x*x)-k) U T U le_rfl)
  unfold atomicSite constrainedSite
  have W' := mul_le_mul_of_nonneg_left W G
  linarith only [W']

theorem constrainedSiteBox_sound {r : Row} {B : RowI} {X AX AXX : QInterval}
    {α β k x : ℝ}
    (Iα : Holds B.nA α) (IB : Holds B.nB β) (IK : Holds B.nK k)
    (HX : Holds X x) (HA : Holds AX (A0 x)) (HB : Holds AXX (A0 (x*x)))
    (X0 : 0<X.lo) (M0 : 0<r.m) :
    Holds (constrainedSiteBox r B X AX AXX) (constrainedSite α 0.2224 (r.m:ℝ) k (r.tau:ℝ) β (r.eta:ℝ) x) := by
  have G : Holds gammaI (0.2224:ℝ) := by
    simpa only [gammaI,Rat.cast_ofScientific] using point_ok (0.2224:ℚ)
  unfold constrainedSiteBox constrainedSite
  have P := add_ok (rmul_ok (rdiv_ok HX (point_ok r.m) M0) (sub_ok HB IK))
    (rdiv_ok (rmul_ok (sqI_ok (point_ok r.tau)) (point_ok r.m)) HX X0)
  exact add_ok (sub_ok (add_ok (rmul_ok Iα HB) (rmul_ok G P)) (rmul_ok IB HA))
    (rdiv_ok (rmul_ok (point_ok r.eta) (point_ok r.m)) HX X0)

theorem log_point001_lt_m689 : log (1-(0.999:ℝ))≤ -6.89 := by
  have U : (2:ℝ)^199≤(1000:ℝ)^20 := by norm_num
  have L := log_le_log (by positivity : (0:ℝ)<2^199) U
  rw [log_pow,log_pow] at L
  norm_num at L
  rw [show (1-(0.999:ℝ))=(1000:ℝ)⁻¹ by norm_num,log_inv]
  linarith only [L,log_two_gt_d9]

theorem highDerivativeCheck_sound {r : Row} {B : RowI} {AQ X Y : QInterval}
    {α β k δ q x y : ℝ}
    (a : Holds B.nA α) (b : Holds B.nB β) (kI : Holds B.nK k)
    (α0 : 0≤α) (η0 : 0≤(r.eta:ℝ)) (τ0 : 0<(r.tau:ℝ))
    (xQ : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (qQ : q∈Ioc (0:ℝ) 1)
    (xy1 : x≤q) (xy2 : q≤y) (x1 : x<1)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (H : highDerivativeCheck r B AQ X Y=true) :
    let m : ℝ := (r.m:ℝ)
    let τ : ℝ := (r.tau:ℝ)
    let η : ℝ := (r.eta:ℝ)
    let Fx := atomicSite α 0.2224 m k τ δ β η x
    0<A0 x-A0 y ∧ A0 (y*y)≤k ∧
      0≤leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y ∧
      leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y*log (1-0.999)+
        boundedRest α 0.2224 m k τ β η x (A0 q) y≤0 := by
  dsimp only
  unfold highDerivativeCheck at H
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
      have J : 0≤C0box.lo ∧ 0≤C1box.lo ∧ Rbox.hi-6.89*C1box.lo≤0 := of_decide_eq_true H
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
      have RQ : (Rbox.hi:ℝ)-(6.89:ℝ)*(C1box.lo:ℝ)≤0 := by
        have L : ((Rbox.hi-6.89*C1box.lo:ℚ):ℝ)≤((0:ℚ):ℝ) := Rat.cast_le.mpr J.2.2
        push_cast [Rat.cast_ofScientific] at L
        exact L
      have LC := mul_le_mul_of_nonneg_left log_point001_lt_m689 c10
      have CC := mul_le_mul_of_nonneg_left c1lo (by norm_num : (0:ℝ)≤6.89)
      refine ⟨dp,kY,c10,?_⟩
      change c1*log (1-(0.999:ℝ))+boundedRest α 0.2224 m k τ β η x (A0 q) y≤0
      exact (add_le_add LC R').trans (by linarith only [CC,RQ])
    · contradiction
  · contradiction

end FranklV22YZLateAllowance136HighEdgeSound
#print axioms FranklV22YZLateAllowance136HighEdgeSound.highDerivativeCheck_sound
