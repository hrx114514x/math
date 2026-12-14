import Suite.FranklS31CenteredBox
import Suite.FranklS31PairPartial
import Suite.FranklS31TightRowOneSourceIdentity

namespace FranklS31CenteredBox
open FranklS31Directed FranklS31CenteredDerivative
open FranklS31TightRowOne
  (E C sq a0 V P m z energy M k hdelta shiftD tau eta feat stress site commonLow commonHigh fixed
   rat_real add_real sub_real mul_real div_real neg_real zero_real one_real two_real
   A0_real V_real feature_real penalty_real M_real)
open FranklV22YZEarlyTangent (A0)
open FranklS31ActualFeatureSeries (rateFeature alpha)
open FranklS31ActualNorm (fit scale)
open FranklS31ActualTileReduction (gram)

theorem lnE (ρ : ℕ→ℝ) (v : E) : v.ln.real ρ=Real.log (v.real ρ) := rfl
theorem sqrtE (ρ : ℕ→ℝ) (v : E) : v.sqrt.real ρ=Real.sqrt (v.real ρ) := rfl
theorem meetE (ρ : ℕ→ℝ) (a b : E) :
    (Expr.meet a b).real ρ=min (a.real ρ) (b.real ρ) := rfl

theorem dAE_real (ρ : ℕ→ℝ) (v : E) : (dAE v).real ρ=A0s (v.real ρ) := by
  unfold dAE A0s
  simp only [FranklS31TightRowOne.sq,div_real,sub_real,one_real,lnE,mul_real,pow_two]

theorem dVE_real (ρ : ℕ→ℝ) (v : E) : (dVE v).real ρ=Vs (v.real ρ) := by
  unfold dVE Vs
  simp only [FranklS31TightRowOne.sq,div_real,add_real,sub_real,one_real,lnE,mul_real,pow_two]

theorem dPE_real (ρ : ℕ→ℝ) (v : E) : (dPE v).real ρ=penaltySlope (v.real ρ) := by
  unfold dPE dpPoly penaltySlope scale
  simp only [add_real,mul_real,neg_real,sub_real,rat_real,M_real,dVE_real,Finset.sum_range_succ]
  norm_num [fit]
  <;> ring

theorem feature_deriv_eval (ρ : ℕ→ℝ) (v : E) :
    (dFeatureE v).real ρ=featureSlope (v.real ρ) := by
  unfold dFeatureE featureSlope alpha
  simp only [sub_real,mul_real,rat_real,dAE_real]
  norm_num

noncomputable def realSite (free : Bool) (v : ℝ) :=
  let R := fun _=>0
  let c := if free then commonFreeHinge (k.real R) (tau.real R) (m.real R)
    (hdelta.real R) (shiftD.real R) v else commonConstrained (k.real R) (tau.real R) (m.real R) v
  (-2*M.real R*FranklS31ActualFeatureSeries.V v-FranklS31ActualFeatureSeries.pen (v*v)+energy.real R*c+
    eta.real R*m.real R/v)

noncomputable def siteDerivative (free : Bool) (v : ℝ) :=
  let R := fun _=>0
  let d := siteD (k.real R) v
  let ds := siteDs v
  let cp := if free then (tau.real R)*ds/Real.sqrt d
    else (d+v*ds)/(m.real R)-(m.real R)*(tau.real R)^2/v^2
  (-2*M.real R*Vs v-2*v*penaltySlope (v*v)+energy.real R*cp-eta.real R*m.real R/v^2)

theorem site_eval (ρ : ℕ→ℝ) (free : Bool) (v : E) :
    (site v (if free then commonLow v else commonHigh v)).real ρ=realSite free (v.real ρ) := by
  cases free <;>
    simp only [Bool.false_eq_true,if_false,if_true,site,commonLow,commonHigh,realSite,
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
        partialX (A0 (q.real ρ)) 0.015095317 0.0099923 0.1035
          (realSite true) (realSite false) (siteDerivative true) (x.real ρ) (y.real ρ)
      else partialY (A0 (q.real ρ)) 0.015095317 0.0099923 0.1035
          (realSite true) (realSite false) (siteDerivative false) (x.real ρ) (y.real ρ)) := by
  have X : (site x (commonLow x)).real ρ = realSite true (x.real ρ) := site_eval ρ true x
  have Y : (site y (commonHigh y)).real ρ = realSite false (y.real ρ) := site_eval ρ false y
  have Hz : z.real ρ=z.real (fun _=>0) := rfl
  cases forX <;>
    simp only [Bool.false_eq_true,if_false,if_true,partialE,partialX,partialY,weight,weightX,weightY,gram,
      add_real,sub_real,mul_real,div_real,neg_real,one_real,two_real,FranklS31TightRowOne.sq,A0_real,rat_real,
      feature_real,dAE_real,dPE_real,feature_deriv_eval,site_slope_eval,penalty_real,X,Y,Hz]
  <;> norm_num
  <;> congr 1
  <;> ring
  <;> simp

noncomputable def score (q x y : ℝ) :=
  let F := (fixed (C 0.8556)).real (fun _=>0)
  z.real (fun _=>0)*pairScore F (A0 q) 0.015095317 0.0099923 0.1035
    (realSite true) (realSite false) x y

def PEnv (x y : ℝ) : ℕ→ℝ
  | 0 => 0.8556 | 1 => x | 2 => y | _ => 0

theorem score_eval (x y : ℝ) : stress.real (PEnv x y)=score 0.8556 x y := by
  rw [FranklS31TightRowOne.stress_matches_source_components]
  have X : (site (.coord 1) (commonLow (.coord 1))).real (PEnv x y)=realSite true x :=
    site_eval (PEnv x y) true (.coord 1)
  have Y : (site (.coord 2) (commonHigh (.coord 2))).real (PEnv x y)=realSite false y :=
    site_eval (PEnv x y) false (.coord 2)
  simp only [X,Y,score,pairScore,PEnv,Expr.real,weight,FranklS31FeatureGram.s31HighN]
  have eq : (fixed (.coord 0)).real (PEnv x y)=(fixed (C 0.8556)).real (fun _=>0) := by
    unfold fixed
    simp only [sub_real,add_real,mul_real,div_real,A0_real,Expr.real,PEnv,rat_real]
    norm_num <;> rfl
  have mz : z.real (PEnv x y)=z.real (fun _=>0) := rfl
  rw [eq,mz]
  norm_num
  <;> ring

end FranklS31CenteredBox
#print axioms FranklS31CenteredBox.partial_eval
#print axioms FranklS31CenteredBox.score_eval
