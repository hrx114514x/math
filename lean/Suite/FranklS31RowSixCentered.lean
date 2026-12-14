import Suite.FranklS31CenteredBoxInterp
import Suite.FranklS31RowOneOuterBox
import Suite.FranklS31TailTransfer

namespace FranklS31RowSixCenteredStress
open Set
def R (q x y : ℝ) : Nat→ℝ
  | 0 => q | 1 => x | 2 => y | _ => 0
open FranklS31Directed FranklS31SevenSingleton
open FranklS31ActualSmallTail FranklS31TailNumerics
open FranklS31TwoRateWeight FranklS31OriginalDebitDifference FranklS31FeatureGram
open FranklS31ActualTileReduction (gram)
open FranklS31InsideFittedBand (fixedE βE centerQ priceE kE etaE tauE)
open FranklS31TightRowOne (E C sq m z hdelta charge sub_real add_real mul_real div_real rat_real zero_real one_real two_real A0_real penalty_real feature_real)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000

def mixedStress : E :=
  let q := (.coord 0 : E)
  let x := (.coord 1 : E)
  let y := (.coord 2 : E)
  let w := (FranklS31TightRowOne.a0 q-FranklS31TightRowOne.a0 y)/
    (FranklS31TightRowOne.a0 x-FranklS31TightRowOne.a0 y)
  z*(fixedE 5+βE*FranklS31TightRowOne.a0 q+w*siteAST 5 true x+(1-w)*siteAST 5 false y+
    w*(1-w)*(FranklS31TightRowOne.P (sq x)+FranklS31TightRowOne.P (sq y)-
    2*FranklS31TightRowOne.P (x*y))+priceE 5 (w*FranklS31TightRowOne.feat x+(1-w)*FranklS31TightRowOne.feat y))

theorem scaled_row_six_is_actual (q x y : ℝ)
    (hx : 0≤branchR (5:Fin 7) x) (hy : branchR (5:Fin 7) y<0) :
    mixedStress.real (R q x y)=actualPair (5:Fin 7) q x y := by
  have LX : (siteAST 5 true (.coord 1)).real (R q x y) = actualSite (5:Fin 7) x := by
    rw [actualSite,if_pos hx]
    rfl
  have HY : (siteAST 5 false (.coord 2)).real (R q x y) = actualSite (5:Fin 7) y := by
    rw [actualSite,if_neg (not_le.mpr hy)]
    rfl
  have Z : z.real (R q x y)=constR z := rfl
  have F : (fixedE (5:Fin 7)).real (R q x y)=constR (fixedE (5:Fin 7)) := rfl
  have B : βE.real (R q x y)=constR βE := rfl
  unfold mixedStress priceE
  simp only [mul_real,sub_real,add_real,div_real]
  rw [LX,HY,Z,F,B]
  unfold actualPair rowPair twoRateWeight gram s31HighN reciprocalPoly
  simp only [mul_real,sub_real,add_real,div_real,rat_real,zero_real,one_real,two_real,A0_real,Expr.real,
    penalty_real,feature_real,FranklS31TightRowOne.sq,R]
  norm_num [pow_two]

#print axioms scaled_row_six_is_actual

end
end FranklS31RowSixCenteredStress

namespace FranklS31RowSixCenteredEval
open FranklS31Directed FranklS31CenteredDerivative FranklS31CenteredBox
open FranklS31FeatureGram FranklS31ActualSmallTail FranklS31SevenSingleton
open FranklS31InsideFittedBand (tauE etaE kE centerQ)
open FranklS31ActualFeatureSeries (rateFeature alpha)
open FranklS31ActualTileReduction (gram)
open FranklS31TightRowOne
  (E C sq a0 V P m z energy M hdelta charge feat rat_real add_real sub_real mul_real div_real
   neg_real zero_real one_real two_real A0_real V_real feature_real penalty_real)
open FranklV22YZEarlyTangent (A0)
open Real
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

def shiftE : E := 2*charge/(m*(tauE 5)+(.sqrt (sq (m*(tauE 5))-charge)))

def dSiteE (free : Bool) (v : E) : E :=
  let d := a0 (sq v)-kE 5
  let ds := 2*v*dAE (sq v)
  let cp := if free then tauE 5*ds/Expr.sqrt d else (d+v*ds)/m-m*sq (tauE 5)/sq v
  (-2*M*dVE v-2*v*dPE (sq v)+energy*cp-etaE 5*m/sq v)

def partialE (forX : Bool) (q x y : E) : E :=
  let denom := a0 x-a0 y
  let w := (a0 q-a0 y)/denom
  let wx := -w*dAE x/denom
  let wy := -(1-w)*dAE y/denom
  let sx := siteAST 5 true x
  let sy := siteAST 5 false y
  let gx := feat x
  let gy := feat y
  let g := P (sq x)+P (sq y)-2*P (x*y)
  let f := gy+w*(gx-gy)
  let balance := sx-sy+(1-2*w)*g
  let dprice := 2*(f-C (centerQ 5))/C 0.015095317+C (stripe 5).ξ
  let dgx := 2*(x*dPE (sq x)-y*dPE (x*y))
  let dgy := 2*(y*dPE (sq y)-x*dPE (x*y))
  if forX then
    z*(w*dSiteE true x+wx*balance+w*(1-w)*dgx+
      dprice*(w*dFeatureE x+wx*(gx-gy)))
  else
    z*((1-w)*dSiteE false y+wy*balance+w*(1-w)*dgy+
      dprice*((1-w)*dFeatureE y+wy*(gx-gy)))

noncomputable def realSite (free : Bool) (v : ℝ) :=
  let R := fun _=>0
  let c := if free then commonFreeHinge ((kE 5).real R) ((tauE 5).real R) (m.real R)
    (hdelta.real R) (shiftE.real R) v else commonConstrained ((kE 5).real R) ((tauE 5).real R) (m.real R) v
  (-2*M.real R*FranklS31ActualFeatureSeries.V v-FranklS31ActualFeatureSeries.pen (v*v)+energy.real R*c+
    (etaE 5).real R*m.real R/v)

noncomputable def siteDerivative (free : Bool) (v : ℝ) :=
  let R := fun _=>0
  let d := siteD ((kE 5).real R) v
  let ds := siteDs v
  let cp := if free then ((tauE 5).real R)*ds/Real.sqrt d
    else (d+v*ds)/(m.real R)-(m.real R)*((tauE 5).real R)^2/v^2
  (-2*M.real R*Vs v-2*v*penaltySlope (v*v)+energy.real R*cp-(etaE 5).real R*m.real R/v^2)

theorem site_eval (ρ : ℕ→ℝ) (free : Bool) (v : E) :
    (siteAST 5 free v).real ρ=realSite free (v.real ρ) := by
  cases free <;>
    simp only [Bool.false_eq_true,if_false,if_true,siteAST,commonAST,shiftE,realSite,
      commonFreeHinge,commonFree,extraGain,commonConstrained,siteD,FranklS31TightRowOne.sq,sub_real,mul_real,add_real,div_real,
      neg_real,zero_real,two_real,V_real,penalty_real,A0_real,sqrtE,meetE,pow_two]
  <;> rfl

theorem site_slope_eval (ρ : ℕ→ℝ) (free : Bool) (v : E) :
    (dSiteE free v).real ρ=siteDerivative free (v.real ρ) := by
  cases free <;>
    simp only [Bool.false_eq_true,if_false,if_true,dSiteE,siteDerivative,siteD,siteDs,
      FranklS31TightRowOne.sq,sub_real,mul_real,add_real,div_real,neg_real,zero_real,two_real,dAE_real,dVE_real,
      dPE_real,A0_real,sqrtE,pow_two]
  <;> rfl

set_option maxHeartbeats 2800000 in
theorem partial_eval (ρ : ℕ→ℝ) (forX : Bool) (q x y : E) :
    (partialE forX q x y).real ρ =
      z.real (fun _=>0)*(if forX then
        partialX (A0 (q.real ρ)) 0.015095317 ((stripe 5).ξ:ℝ) ((centerQ 5):ℝ)
          (realSite true) (realSite false) (siteDerivative true) (x.real ρ) (y.real ρ)
      else partialY (A0 (q.real ρ)) 0.015095317 ((stripe 5).ξ:ℝ) ((centerQ 5):ℝ)
          (realSite true) (realSite false) (siteDerivative false) (x.real ρ) (y.real ρ)) := by
  have X : (siteAST 5 true x).real ρ = realSite true (x.real ρ) := site_eval ρ true x
  have Y : (siteAST 5 false y).real ρ = realSite false (y.real ρ) := site_eval ρ false y
  have Hz : z.real ρ=z.real (fun _=>0) := rfl
  cases forX <;>
    simp only [Bool.false_eq_true,if_false,if_true,partialE,partialX,partialY,weight,weightX,weightY,gram,
      add_real,sub_real,mul_real,div_real,neg_real,one_real,two_real,FranklS31TightRowOne.sq,A0_real,rat_real,
      feature_real,dAE_real,dPE_real,feature_deriv_eval,site_slope_eval,penalty_real,X,Y,Hz]
  <;> norm_num
  <;> congr 1
  <;> ring
  <;> simp


end
end FranklS31RowSixCenteredEval
#print axioms FranklS31RowSixCenteredEval.partial_eval

namespace FranklS31RowSixCentered
open Set Real
open FranklS31Directed FranklS31CenteredDerivative FranklS31CenteredRectangle
open FranklS31CenteredBox (sqrtE)
open FranklS31RowSixCenteredStress (mixedStress scaled_row_six_is_actual)
open FranklS31RowSixCenteredEval (shiftE)
open FranklS31ActualSmallTail FranklS31TailNumerics FranklS31SevenSingleton
open FranklS31FeatureGram FranklS31OriginalDebitDifference FranklS31AllOriginalRankDebits
open FranklS31ActualTileReduction (gram)
open FranklS31TwoRateWeight (pair_q_endpoint_floor rowPair)
open FranklS31InsideFittedBand (mass_eval fixedE βE centerQ priceE tauE etaE kE)
open FranklS31TightRowOne (E C a0 sq m z M energy hdelta sub_real mul_real div_real add_real rat_real A0_real
  neg_real zero_real one_real two_real feat P feature_real penalty_real)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000
set_option pp.maxSteps 1500

def RX : E := FranklS31RowSixCenteredEval.partialE true (.coord 0) (.coord 1) (.coord 2)
def RY : E := FranklS31RowSixCenteredEval.partialE false (.coord 0) (.coord 1) (.coord 2)
def hingeSafe : E := hdelta-shiftE*Expr.sqrt (a0 (sq (.coord 1))-kE 5)
def rootPositive : E := a0 (sq (.coord 1))-kE 5
def lowBranch : E := tailBranch 5 (.coord 1)
def highBranch : E := -(tailBranch 5 (.coord 2))

def boxRegion (p a b c d : ℚ) : ℕ→Box
  | 0 => Box.point p
  | 1 => ⟨a,b⟩
  | 2 => ⟨c,d⟩
  | _ => Box.point 0

def mid (a b : ℚ) := (a+b)/2
def rad (a b : ℚ) := (b-a)/2

def checkedOuter (p a b c d : ℚ) : Bool :=
  let ρ := boxRegion p a b c d
  let mx := mid a b
  let my := mid c d
  let midPt := mixedStress.intervalFast (boxRegion p mx mx my my)
  let dX := RX.intervalFast ρ
  let dY := RY.intervalFast ρ
  let gh := hingeSafe.intervalFast ρ
  let rp := rootPositive.intervalFast ρ
  let lo := lowBranch.intervalFast ρ
  let hi := highBranch.intervalFast ρ
  midPt.1 && dX.1 && dY.1 && gh.1 && rp.1 && lo.1 && hi.1 &&
  decide (0<gh.2.lo ∧ 0<rp.2.lo ∧ 0<lo.2.lo ∧ 0<hi.2.lo ∧
    (0.03015:ℚ)≤midPt.2.lo-rad a b*max |dX.2.lo| |dX.2.hi|-rad c d*max |dY.2.lo| |dY.2.hi|)

def bothCheckedOuter (a b c d : ℚ) : Bool :=
  checkedOuter 0.8556 a b c d && checkedOuter 0.85248 a b c d

def adaptiveOuter (a b c d : ℚ) : ℕ→Bool
  | 0 => bothCheckedOuter a b c d
  | n+1 =>
    if bothCheckedOuter a b c d then true
    else if d-c≤b-a then
      adaptiveOuter a (mid a b) c d n && adaptiveOuter (mid a b) b c d n
    else adaptiveOuter a b c (mid c d) n && adaptiveOuter a b (mid c d) d n


def outerEnv (q x y : ℝ) : ℕ→ℝ
  | 0 => q | 1 => x | 2 => y | _ => 0

abbrev rhoZero : ℕ→ℝ := fun _=>0

def realFixed (p : ℚ) : ℝ := constR (fixedE 5)+constR βE*A0 (p:ℝ)

def realScore (p : ℚ) (x y : ℝ) : ℝ :=
  z.real rhoZero*pairScore (realFixed p) (A0 (p:ℝ)) 0.015095317
    ((stripe 5).ξ:ℝ) ((centerQ 5):ℝ)
    (FranklS31RowSixCenteredEval.realSite true) (FranklS31RowSixCenteredEval.realSite false) x y

theorem realScore_eval (p : ℚ) (x y : ℝ) :
    mixedStress.real (outerEnv p x y)=realScore p x y := by
  have X : (siteAST 5 true (.coord 1)).real (outerEnv p x y)=FranklS31RowSixCenteredEval.realSite true x :=
    FranklS31RowSixCenteredEval.site_eval _ true _
  have Y : (siteAST 5 false (.coord 2)).real (outerEnv p x y)=FranklS31RowSixCenteredEval.realSite false y :=
    FranklS31RowSixCenteredEval.site_eval _ false _
  have Z : z.real (outerEnv p x y)=z.real rhoZero := rfl
  have F : (fixedE 5).real (outerEnv p x y)=constR (fixedE 5) := rfl
  have B : βE.real (outerEnv p x y)=constR βE := rfl
  unfold mixedStress realScore pairScore realFixed priceE reciprocalPoly
  simp only [add_real,sub_real,mul_real,div_real,zero_real,one_real,two_real,rat_real,A0_real,X,Y,
    outerEnv,Expr.real,weight,gram,feature_real,penalty_real,FranklS31TightRowOne.sq]
  rw [Z,F,B]
  norm_num [pow_two,s31HighN]
  <;> ring

private theorem box_env (p : ℚ) {a b c d : ℚ} {x y : ℝ}
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ)) :
    ∀ i,(boxRegion p a b c d i).Holds (outerEnv p x y i) := by
  intro i
  rcases i with _|i
  · exact holds_point p
  rcases i with _|i
  · exact hx
  rcases i with _|i
  · exact hy
  · change (Box.point (0:ℚ)).Holds (0:ℝ)
    simpa only [Rat.cast_zero] using holds_point (0:ℚ)

private theorem abs_le_box_outer {u l h : ℝ} (hu : u∈Icc l h) :
    |u|≤max |l| |h| := by
  refine abs_le.mpr ⟨?_,?_⟩
  · exact (neg_le_neg (le_max_left |l| |h|)).trans ((neg_abs_le l).trans hu.1)
  · exact hu.2.trans ((le_abs_self h).trans (le_max_right |l| |h|))

private theorem siteX_diff_outer {u : ℝ} (hp : u∈Ioo (0:ℝ) 1)
    (hd : siteD ((kE 5).real rhoZero) u≠0)
    (hg : 0<extraGain ((kE 5).real rhoZero) (hdelta.real rhoZero) (shiftE.real rhoZero) u) :
    HasDerivAt (FranklS31RowSixCenteredEval.realSite true) (FranklS31RowSixCenteredEval.siteDerivative true u) u := by
  have H := site_derivative (M.real rhoZero) (energy.real rhoZero) ((etaE 5).real rhoZero) (m.real rhoZero)
    (commonFreeHinge ((kE 5).real rhoZero) ((tauE 5).real rhoZero) (m.real rhoZero) (hdelta.real rhoZero)
      (shiftE.real rhoZero)) hp
    (commonFreeHinge_inactive_derivative ((kE 5).real rhoZero) ((tauE 5).real rhoZero) (m.real rhoZero)
      (hdelta.real rhoZero) (shiftE.real rhoZero) hp hd hg)
  exact H

private theorem siteY_diff_outer {v : ℝ} (hp : v∈Ioo (0:ℝ) 1) :
    HasDerivAt (FranklS31RowSixCenteredEval.realSite false) (FranklS31RowSixCenteredEval.siteDerivative false v) v := by
  exact site_derivative (M.real rhoZero) (energy.real rhoZero) ((etaE 5).real rhoZero) (m.real rhoZero)
    (commonConstrained ((kE 5).real rhoZero) ((tauE 5).real rhoZero) (m.real rhoZero)) hp
    (commonConstrained_derivative ((kE 5).real rhoZero) ((tauE 5).real rhoZero) (m.real rhoZero) hp)

private theorem in_box_slope {a b : ℚ} {x : ℝ} (hx : x∈Icc (a:ℝ) (b:ℝ)) :
    |x-(mid a b:ℝ)|≤(rad a b:ℝ) := by
  unfold mid rad
  push_cast
  exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

private theorem box_mid_inside {a b : ℚ} {x : ℝ} (hx : x∈Icc (a:ℝ) (b:ℝ)) :
    (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
  unfold mid
  constructor <;> push_cast <;> linarith only [hx.1,hx.2]

theorem checkedOuter_sound (p : ℚ) {a b c d : ℚ} {x y : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hc : checkedOuter p a b c d=true) :
    (0.03015:ℝ)≤realScore p x y ∧
      0<lowBranch.real (outerEnv p x y) ∧ 0<highBranch.real (outerEnv p x y) := by
  let ρ := boxRegion p a b c d
  let dX := RX.intervalFast ρ
  let dY := RY.intervalFast ρ
  simp only [checkedOuter,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨hmid,hxok⟩,hyok⟩,hgh⟩,hrp⟩,hlo⟩,hhi⟩,
    ghpos,rppos,hlopos,hhipos,allbound⟩
  have absB (u v : ℝ) (hu : u∈Icc (a:ℝ) (b:ℝ)) (hv : v∈Icc (c:ℝ) (d:ℝ)) :
      HasDerivAt (fun s=>realScore p s v) (RX.real (outerEnv p u v)) u ∧
      HasDerivAt (realScore p u) (RY.real (outerEnv p u v)) v := by
    have uv : u<v := lt_of_le_of_lt hu.2 (sep.trans_le hv.1)
    have uI : u∈Ioo (0:ℝ) 1 := ⟨apos.trans_le hu.1,uv.trans (hv.2.trans_lt done)⟩
    have vI : v∈Ioo (0:ℝ) 1 := ⟨uI.1.trans uv,hv.2.trans_lt done⟩
    have hD : A0 u≠A0 v := ne_of_gt (A0_anti_Ioc ⟨uI.1,uI.2.le⟩ ⟨vI.1,vI.2.le⟩ uv)
    have RG := box_env p hu hv
    have G := intervalFast_sound hingeSafe _ _ RG hgh
    have P := intervalFast_sound rootPositive _ _ RG hrp
    have GP : 0<hingeSafe.real (outerEnv p u v) :=
      (by exact_mod_cast ghpos : (0:ℝ)<_).trans_le G.1
    have PP : 0<rootPositive.real (outerEnv p u v) :=
      (by exact_mod_cast rppos : (0:ℝ)<_).trans_le P.1
    simp only [rootPositive,sub_real,A0_real,FranklS31TightRowOne.sq,mul_real,Expr.real,outerEnv,rat_real] at PP
    simp only [hingeSafe,sub_real,mul_real,sqrtE,A0_real,FranklS31TightRowOne.sq,Expr.real,outerEnv,rat_real] at GP
    have PP' : 0<siteD ((kE 5).real rhoZero) u := PP
    have GP' : 0<extraGain ((kE 5).real rhoZero) (hdelta.real rhoZero) (shiftE.real rhoZero) u := GP
    have hs := siteX_diff_outer uI (ne_of_gt PP') GP'
    have ht := siteY_diff_outer vI
    have X := pair_x_derivative (realFixed p) (A0 p) 0.015095317 ((stripe 5).ξ:ℝ) ((centerQ 5):ℝ)
      (FranklS31RowSixCenteredEval.realSite true) (FranklS31RowSixCenteredEval.realSite false) (FranklS31RowSixCenteredEval.siteDerivative true) uI vI hD hs
    have Y := pair_y_derivative (realFixed p) (A0 p) 0.015095317 ((stripe 5).ξ:ℝ) ((centerQ 5):ℝ)
      (FranklS31RowSixCenteredEval.realSite true) (FranklS31RowSixCenteredEval.realSite false) (FranklS31RowSixCenteredEval.siteDerivative false) uI vI hD ht
    constructor
    · rw [RX,FranklS31RowSixCenteredEval.partial_eval]
      exact X.const_mul _
    · rw [RY,FranklS31RowSixCenteredEval.partial_eval]
      exact Y.const_mul _
  have xC := box_mid_inside hx
  have yC := box_mid_inside hy
  obtain ⟨u,hu,v,hv,he⟩ := centered_rectangle_identity (realScore p)
    (fun u v=>RX.real (outerEnv p u v)) (fun u v=>RY.real (outerEnv p u v)) hx hy xC yC
    (fun u hu v hv=>(absB u v hu hv).1) (fun u hu v hv=>(absB u v hu hv).2)
  have XX := intervalFast_sound RX _ _ (box_env p hu hy) hxok
  have YY := intervalFast_sound RY _ _ (box_env p xC hv) hyok
  have MM := intervalFast_sound mixedStress _ _ (box_env p
    (show (mid a b:ℝ)∈Icc (mid a b:ℝ) (mid a b:ℝ) from ⟨le_rfl,le_rfl⟩)
    (show (mid c d:ℝ)∈Icc (mid c d:ℝ) (mid c d:ℝ) from ⟨le_rfl,le_rfl⟩)) hmid
  rw [realScore_eval] at MM
  have XP : |RX.real (outerEnv p u y)|≤((max |dX.2.lo| |dX.2.hi|:ℚ):ℝ) := by
    simpa only [Rat.cast_max,Rat.cast_abs] using abs_le_box_outer XX
  have YP : |RY.real (outerEnv p (mid a b) v)|≤((max |dY.2.lo| |dY.2.hi|:ℚ):ℝ) := by
    simpa only [Rat.cast_max,Rat.cast_abs] using abs_le_box_outer YY
  have bound (v t B r : ℝ) (hv : |v|≤B) (ht : |t|≤r) : -(r*B)≤v*t := by
    have h := mul_le_mul hv ht (abs_nonneg _) ((abs_nonneg v).trans hv)
    rw [←abs_mul,mul_comm B] at h
    exact (neg_le_neg h).trans (neg_abs_le _)
  have HH := (Rat.cast_le (K:=ℝ)).2 allbound
  push_cast at HH
  have bx := bound _ _ _ _ XP (in_box_slope hx)
  have by' := bound _ _ _ _ YP (in_box_slope hy)
  simp only [Rat.cast_max,Rat.cast_abs] at bx by'
  norm_num at HH
  have BB := box_env p hx hy
  have BG₁ := intervalFast_sound lowBranch _ _ BB hlo
  have BG₂ := intervalFast_sound highBranch _ _ BB hhi
  refine ⟨?_,?_,?_⟩
  · rw [show (0.03015:ℝ)=603/20000 by norm_num]
    dsimp [dX,dY,ρ] at bx by'
    linarith only [he,HH,bx,by',MM.1]
  · exact (by exact_mod_cast hlopos : (0:ℝ)<_).trans_le BG₁.1
  · exact (by exact_mod_cast hhipos : (0:ℝ)<_).trans_le BG₂.1

private theorem realScore_actual (p : ℚ) (x y : ℝ)
    (X : 0<lowBranch.real (outerEnv p x y))
    (Y : 0<highBranch.real (outerEnv p x y)) :
    realScore p x y=actualPair (5:Fin 7) (p:ℝ) x y := by
  rw [←realScore_eval]
  have hy : branchR (5:Fin 7) y<0 := by
    change 0<(-(tailBranch (5:Fin 7) (.coord 2))).real (outerEnv p x y) at Y
    rw [neg_real] at Y
    exact neg_pos.mp Y
  exact scaled_row_six_is_actual p x y X.le hy

private theorem actual_row_six_debit_upper : exactDebit (0.2774133:ℝ)≤0.03715 := by
  have H := exact_seven_debit_upper (5:Fin 7)
  have EK : (originalSeven (5:Fin 7)).κ=(0.2774133:ℚ) := by decide +kernel
  have EU : (originalSeven (5:Fin 7)).upperDebit=(0.03715:ℚ) := by decide +kernel
  rw [EK,EU] at H
  norm_num at H ⊢
  exact H

theorem both_sound {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (H : bothCheckedOuter a b c d=true) :
    -(0.007:ℝ)≤actualPair (5:Fin 7) q x y-exactDebit 0.2774133 := by
  simp only [bothCheckedOuter,Bool.and_eq_true] at H
  obtain ⟨HL,X,Y⟩ := checkedOuter_sound 0.85248 apos sep done hx hy H.2
  obtain ⟨HR,X',Y'⟩ := checkedOuter_sound 0.8556 apos sep done hx hy H.1
  rw [realScore_actual _ _ _ X Y] at HL
  rw [realScore_actual _ _ _ X' Y'] at HR
  let Z := constR z
  have hz : 0<Z := by change 0<z.real (tailEnv 0); rw [FranklS31InsideFittedBand.mass_eval]; norm_num
  let p (u : ℝ) := rowPair x y (constR (fixedE (5:Fin 7))) (constR βE)
    (actualSite (5:Fin 7) x) (actualSite (5:Fin 7) y) (centerQ (5:Fin 7)) (stripe (5:Fin 7)).ξ u
  have floorAt (u : ℝ) (h : (0.03015:ℝ)≤actualPair (5:Fin 7) u x y) :
      (0.03015:ℝ)/Z≤p u := by
    apply (div_le_iff₀ hz).2
    change (0.03015:ℝ)≤Z*p u at h
    linarith only [h]
  have hL := floorAt 0.85248 (by convert HL using 1)
  have hR := floorAt 0.8556 (by convert HR using 1)
  have hxy : x<y := hx.2.trans_lt (sep.trans_le hy.1)
  have xI : x∈Ioc (0:ℝ) 1 := ⟨apos.trans_le hx.1,hxy.le.trans (hy.2.trans done.le)⟩
  have yI : y∈Ioc (0:ℝ) 1 := ⟨xI.1.trans hxy,hy.2.trans done.le⟩
  have L := pair_q_endpoint_floor xI yI hxy (by norm_num [Set.mem_Ioc])
    (by norm_num [Set.mem_Ioc]) hq hL hR
  have S : (0.03015:ℝ)≤actualPair (5:Fin 7) q x y := by
    have E := (div_le_iff₀ hz).1 L
    change (0.03015:ℝ)≤Z*p q
    linarith only [E]
  linarith only [S,actual_row_six_debit_upper]

theorem adaptive_sound (n : ℕ) {a b c d : ℚ} {x y q : ℝ}
    (apos : (0:ℝ)<a) (sep : (b:ℝ)<c) (done : (d:ℝ)<1)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ))
    (hq : q∈Icc (0.85248:ℝ) 0.8556) (ok : adaptiveOuter a b c d n=true) :
    -(0.007:ℝ)≤actualPair (5:Fin 7) q x y-exactDebit 0.2774133 := by
  have hm (a b : ℚ) (x : ℝ) (hx : x∈Icc (a:ℝ) (b:ℝ)) :
        (mid a b:ℝ)∈Icc (a:ℝ) (b:ℝ) := by
    unfold mid
    constructor <;> push_cast <;> linarith only [hx.1,hx.2]
  induction n generalizing a b c d with
  | zero => exact both_sound apos sep done hx hy hq ok
  | succ n ih =>
    by_cases H : bothCheckedOuter a b c d=true
    · exact both_sound apos sep done hx hy hq H
    · by_cases hsplit : d-c≤b-a
      · simp only [adaptiveOuter,if_neg H,if_pos hsplit,Bool.and_eq_true] at ok
        have M := hm a b x hx
        rcases le_total x (mid a b:ℝ) with hl|hr
        · exact ih apos (M.2.trans_lt sep) done ⟨hx.1,hl⟩ hy ok.1
        · exact ih (apos.trans_le M.1) sep done ⟨hr,hx.2⟩ hy ok.2
      · simp only [adaptiveOuter,if_neg H,if_neg hsplit,Bool.and_eq_true] at ok
        have M := hm c d y hy
        rcases le_total y (mid c d:ℝ) with hl|hr
        · exact ih apos sep (M.2.trans_lt done) hx ⟨hy.1,hl⟩ ok.1
        · exact ih apos (sep.trans_le M.1) done hx ⟨hr,hy.2⟩ ok.2



end
end FranklS31RowSixCentered
#print axioms FranklS31RowSixCentered.adaptive_sound

namespace FranklS31RowSixCentered
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
set_option maxRecDepth 16000 in
theorem wide_centered_checked : adaptiveOuter 0.5357 0.5363 0.9778 0.9782 5=true := by native_decide

theorem actual_row_six_centered_hotspot {x y q : ℝ}
    (hx : x∈Icc (0.5357:ℝ) 0.5363) (hy : y∈Icc (0.9778:ℝ) 0.9782)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (5:Fin 7) q x y-exactDebit 0.2774133 := by
  have xx : x∈Icc ((0.5357:ℚ):ℝ) ((0.5363:ℚ):ℝ) := by norm_num at hx ⊢; exact hx
  have yy : y∈Icc ((0.9778:ℚ):ℝ) ((0.9782:ℚ):ℝ) := by norm_num at hy ⊢; exact hy
  exact adaptive_sound 5 (by norm_num) (by norm_num) (by norm_num) xx yy hq wide_centered_checked

end FranklS31RowSixCentered
#print axioms FranklS31RowSixCentered.actual_row_six_centered_hotspot
