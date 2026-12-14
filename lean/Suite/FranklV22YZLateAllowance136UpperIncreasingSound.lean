import Suite.FranklV22YZLateAllowance136UpperIncreasingNumerics
import Suite.FranklV22YZLateActualHighEdgeMonotone
import Suite.FranklV22YZLateAllowance136HighEdgeSound
import Mathlib.Data.Complex.ExponentialBounds

namespace FranklV22YZLateAllowance136UpperIncreasingSound
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateAtomBox (A0Box A0Box_sound A0_antitone_closed atomSiteLower_sound)
open FranklV22YZLateWeightBox (intersectUnit intersectUnit_sound)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136HighEdgeNumerics (constrainedSiteBox oneI twoI gammaI)
open FranklV22YZLateAllowance136UpperIncreasingNumerics (derivativeCell topY)
open FranklV22YZLateAllowance136ActualCompact (atomRow)
open FranklV22YZLateActualRateBranchJet (coordDerivBox_sound)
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


open FranklV22YZLateAllowance136HighEdgeSound (log_point001_lt_m689)

theorem log_one_add_large_rate_lower {y : ℝ} (Y : 0.999≤y) :
    (0.67:ℝ)≤log (1+y) := by
  have A : 0<(1+y)/2 := by linarith only [Y]
  have N := log_le_sub_one_of_pos (inv_pos.mpr A)
  rw [log_inv] at N
  have V : ((1+y)/2)⁻¹≤(0.985:ℝ)⁻¹ := by
    exact (inv_le_inv₀ A (by norm_num : (0:ℝ)<0.985)).mpr (by linarith only [Y])
  have E : log (1+y)=log 2+log ((1+y)/2) := by
    have L := log_div (by linarith only [Y] : 1+y≠0) (by norm_num : (2:ℝ)≠0)
    linarith only [L]
  linarith only [N,V,E,log_two_gt_d9]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 9000 in
theorem derivativeCell_sound {r : Row} {B : RowI} {AQ X Y : QInterval}
    {α β k δ q x y : ℝ}
    (a : Holds B.nA α) (b : Holds B.nB β) (kI : Holds B.nK k)
    (d : Holds B.nD δ) (YL : 0.999≤y)
    (xQ : x∈Ioc (0:ℝ) 1) (Y0 : y∈Ioc (0:ℝ) 1) (qQ : q∈Ioc (0:ℝ) 1)
    (xy1 : x≤q) (xy2 : q≤y)
    (HQ : Holds AQ (A0 q)) (HX : Holds X x) (HY : Holds Y y)
    (H : derivativeCell r B AQ X Y=true) :
    let m : ℝ := (r.m:ℝ)
    let τ : ℝ := (r.tau:ℝ)
    let η : ℝ := (r.eta:ℝ)
    let Fx := atomicSite α 0.2224 m k τ δ β η x
    0<A0 x-A0 y ∧ A0 (y*y)≤k ∧
      leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y≤0 ∧
      0≤leadCoeff α 0.2224 m k τ β η x (A0 q) Fx y*log (1-0.999)+
        boundedRest α 0.2224 m k τ β η x (A0 q) y := by
  dsimp only
  unfold derivativeCell at H
  split at H
  · next AX AY AXX AYY AXY SXl DXy eX eY eXX eYY eXY eSX eDX =>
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
      let SX := point SXl
      let SY := constrainedSiteBox r B Y AY AYY
      let Gap := sub (sub (rmul twoI AXY) AXX) AYY
      let balanceI := add (sub SX SY) (rmul (rmul B.nA (sub oneI (rmul twoI W))) Gap)
      let C1box := sub C0box (rdiv (add B.nB (rdiv (point balanceI.lo) (sub AX AY))) (sqI Y))
      let R0 := add (rmul C0box (point 0.67))
        (rmul gammaI (sub (rdiv (sub AYY B.nK) (point r.m))
          (rdiv (rmul (sqI (point r.tau)) (point r.m)) (sqI Y))))
      let Rbox := add (sub R0 (rdiv (rmul (point r.eta) (point r.m)) (sqI Y)))
        (rmul (rmul (rmul (rmul twoI B.nA) W) X) DXy)
      have J : 0≤C0box.lo ∧ C1box.hi≤0 ∧ 0≤Rbox.lo-6.89*C1box.hi := of_decide_eq_true H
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
      have SXL : (SXl:ℝ)≤FX := by
        have gamma0 : 0≤(0.2224:ℝ) := by norm_num
        exact atomSiteLower_sound a IG (point_ok r.m) kI (point_ok r.tau)
          d b (point_ok r.eta) HX gamma0 eSX
      have SX_ : Holds (point SXl) (SXl:ℝ) := point_ok _
      have SY_ := constrainedSiteBox_sound a b kI HY YA YYA py pm
      have GG := sub_ok (sub_ok (rmul_ok I2 XYA) XXA) YYA
      have Bfull := add_ok (sub_ok SX_ SY_) (rmul_ok (rmul_ok a (sub_ok I1 (rmul_ok I2 HW))) GG)
      have Bdown : (balanceI.lo:ℝ)≤FX-FY+α*(1-2*w)*gap x y :=
        Bfull.1.trans (add_le_add_right (sub_le_sub_right SXL FY) _)
      have Bgap := (rdiv_ok (point_ok balanceI.lo) DK pd)
      have C1s := sub_ok C0 (rdiv_ok (add_ok b Bgap) (sqI_ok HY) py2)
      let c1 := leadCoeff α 0.2224 m k τ β η x (A0 q) FX y

      have upperD : (balanceI.lo:ℝ)/(A0 x-A0 y)≤(FX-FY+α*(1-2*w)*gap x y)/(A0 x-A0 y) :=
        div_le_div_of_nonneg_right Bdown dp.le
      have upperC : (β+(balanceI.lo:ℝ)/(A0 x-A0 y))/y^2≤(β+(FX-FY+α*(1-2*w)*gap x y)/(A0 x-A0 y))/y^2 :=
        div_le_div_of_nonneg_right (add_le_add_left upperD β) (sq_nonneg y)
      have c1hi : c1≤(C1box.hi:ℝ) := (sub_le_sub_left upperC c0).trans C1s.2
      have c10 := c1hi.trans (Rat.cast_nonpos.mpr J.2.1)
      have c00 := (Rat.cast_nonneg.mpr J.1).trans C0.1
      have XYP := coordDerivBox_sound (rmul_ok HX HY) eDX
      have R_ := (add_ok (sub_ok (add_ok (rmul_ok C0 (point_ok 0.67))
        (rmul_ok IG (sub_ok (rdiv_ok (sub_ok YYA kI) (point_ok r.m) pm)
          (rdiv_ok (rmul_ok (sqI_ok (point_ok r.tau)) (point_ok r.m)) (sqI_ok HY) py2))))
        (rdiv_ok (rmul_ok (point_ok r.eta) (point_ok r.m)) (sqI_ok HY) py2))
        (rmul_ok (rmul_ok (rmul_ok (rmul_ok I2 a) HW) HX) XYP)).1
      have R' : (Rbox.lo:ℝ)≤boundedRest α 0.2224 m k τ β η x (A0 q) y := by
        have H2 := mul_le_mul_of_nonneg_left (log_one_add_large_rate_lower YL) c00
        have RR : (Rbox.lo:ℝ)≤c0*0.67+0.2224*((A0 (y*y)-k)/m-τ^2*m/y^2)-η*m/y^2+
            2*α*w*x*coordDerivative (x*y) := by
          simpa only [Rat.cast_ofScientific] using R_
        change (Rbox.lo:ℝ)≤c0*log (1+y)+0.2224*((A0 (y*y)-k)/m-τ^2*m/y^2)-η*m/y^2+
          2*α*w*x*coordDerivative (x*y)
        exact RR.trans (add_le_add_right (sub_le_sub_right (add_le_add_right H2 _) _) _)
      have RQ : 0≤(Rbox.lo:ℝ)-(6.89:ℝ)*(C1box.hi:ℝ) := by
        have L : ((0:ℚ):ℝ)≤((Rbox.lo-6.89*C1box.hi:ℚ):ℝ) := Rat.cast_le.mpr J.2.2
        push_cast [Rat.cast_ofScientific] at L
        exact L
      have LC := mul_le_mul_of_nonpos_left log_point001_lt_m689 c10
      have CC := mul_le_mul_of_nonneg_left c1hi (by norm_num : (0:ℝ)≤6.89)
      refine ⟨dp,kY,c10,?_⟩
      change 0≤c1*log (1-(0.999:ℝ))+boundedRest α 0.2224 m k τ β η x (A0 q) y
      have P : 0≤c1*(-6.89)+(Rbox.lo:ℝ) := by linarith only [CC,RQ]
      exact P.trans (add_le_add LC R')
    · contradiction
  · contradiction

end FranklV22YZLateAllowance136UpperIncreasingSound
#print axioms FranklV22YZLateAllowance136UpperIncreasingSound.derivativeCell_sound
