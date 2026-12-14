import Suite.FranklS31CenteredBoxInterp
import Suite.FranklS31TailTransfer

namespace FranklS31RowFourMixedCenteredEval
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

def shiftE : E := 2*charge/(m*(tauE 3)+(.sqrt (sq (m*(tauE 3))-charge)))

def dSiteE (free : Bool) (v : E) : E :=
  let d := a0 (sq v)-kE 3
  let ds := 2*v*dAE (sq v)
  let cp := if free then tauE 3*ds/Expr.sqrt d else (d+v*ds)/m-m*sq (tauE 3)/sq v
  (-2*M*dVE v-2*v*dPE (sq v)+energy*cp-etaE 3*m/sq v)

def partialE (forX : Bool) (q x y : E) : E :=
  let denom := a0 x-a0 y
  let w := (a0 q-a0 y)/denom
  let wx := -w*dAE x/denom
  let wy := -(1-w)*dAE y/denom
  let sx := siteAST 3 true x
  let sy := siteAST 3 false y
  let gx := feat x
  let gy := feat y
  let g := P (sq x)+P (sq y)-2*P (x*y)
  let f := gy+w*(gx-gy)
  let balance := sx-sy+(1-2*w)*g
  let dprice := 2*(f-C (centerQ 3))/C 0.015095317+C (stripe 3).ξ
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
  let c := if free then commonFreeHinge ((kE 3).real R) ((tauE 3).real R) (m.real R)
    (hdelta.real R) (shiftE.real R) v else commonConstrained ((kE 3).real R) ((tauE 3).real R) (m.real R) v
  (-2*M.real R*FranklS31ActualFeatureSeries.V v-FranklS31ActualFeatureSeries.pen (v*v)+energy.real R*c+
    (etaE 3).real R*m.real R/v)

noncomputable def siteDerivative (free : Bool) (v : ℝ) :=
  let R := fun _=>0
  let d := siteD ((kE 3).real R) v
  let ds := siteDs v
  let cp := if free then ((tauE 3).real R)*ds/Real.sqrt d
    else (d+v*ds)/(m.real R)-(m.real R)*((tauE 3).real R)^2/v^2
  (-2*M.real R*Vs v-2*v*penaltySlope (v*v)+energy.real R*cp-(etaE 3).real R*m.real R/v^2)

theorem site_eval (ρ : ℕ→ℝ) (free : Bool) (v : E) :
    (siteAST 3 free v).real ρ=realSite free (v.real ρ) := by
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
        partialX (A0 (q.real ρ)) 0.015095317 ((stripe 3).ξ:ℝ) ((centerQ 3):ℝ)
          (realSite true) (realSite false) (siteDerivative true) (x.real ρ) (y.real ρ)
      else partialY (A0 (q.real ρ)) 0.015095317 ((stripe 3).ξ:ℝ) ((centerQ 3):ℝ)
          (realSite true) (realSite false) (siteDerivative false) (x.real ρ) (y.real ρ)) := by
  have X : (siteAST 3 true x).real ρ = realSite true (x.real ρ) := site_eval ρ true x
  have Y : (siteAST 3 false y).real ρ = realSite false (y.real ρ) := site_eval ρ false y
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
end FranklS31RowFourMixedCenteredEval
#print axioms FranklS31RowFourMixedCenteredEval.partial_eval
