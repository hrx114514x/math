import Suite.FranklS31RowFourWide
import Suite.FranklS31TailTransfer

namespace FranklS31RowSevenHotScore
open Set
open FranklS31Directed FranklS31TightRowFour FranklS31RowFourWide
open FranklS31ActualSmallTail FranklS31TailNumerics FranklS31SevenSingleton
open FranklS31TwoRateWeight FranklS31OriginalDebitDifference FranklS31FeatureGram FranklS31AllOriginalRankDebits
open FranklS31ActualTileReduction (gram)
open FranklS31InsideFittedBand (fixedE βE centerQ priceE kE etaE tauE)
open FranklS31TightRowOne (E C sq m z hdelta charge sub_real add_real mul_real div_real rat_real zero_real one_real two_real A0_real penalty_real feature_real)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 220000
set_option maxRecDepth 13000

def hotspotStress : E :=
  let q := (.coord 0 : E)
  let x := (.coord 1 : E)
  let y := (.coord 2 : E)
  let w := (FranklS31TightRowOne.a0 q-FranklS31TightRowOne.a0 y)/
    (FranklS31TightRowOne.a0 x-FranklS31TightRowOne.a0 y)
  z*(fixedE 6+βE*FranklS31TightRowOne.a0 q+w*siteAST 6 true x+(1-w)*siteAST 6 false y+
    w*(1-w)*(FranklS31TightRowOne.P (sq x)+FranklS31TightRowOne.P (sq y)-
    2*FranklS31TightRowOne.P (x*y))+priceE 6 (w*FranklS31TightRowOne.feat x+(1-w)*FranklS31TightRowOne.feat y))

theorem scaled_row_seven_is_actual (q x y : ℝ)
    (hx : 0<branchR (6:Fin 7) x) (hy : branchR (6:Fin 7) y<0) :
    hotspotStress.real (R q x y)=actualPair (6:Fin 7) q x y := by
  have LX : (siteAST 6 true (.coord 1)).real (R q x y) = actualSite (6:Fin 7) x := by
    rw [actualSite,if_pos hx.le]
    rfl
  have HY : (siteAST 6 false (.coord 2)).real (R q x y) = actualSite (6:Fin 7) y := by
    rw [actualSite,if_neg (not_le.mpr hy)]
    rfl
  have Z : z.real (R q x y)=constR z := rfl
  have F : (fixedE (6:Fin 7)).real (R q x y)=constR (fixedE (6:Fin 7)) := rfl
  have B : βE.real (R q x y)=constR βE := rfl
  unfold hotspotStress priceE
  simp only [mul_real,sub_real,add_real,div_real]
  rw [LX,HY,Z,F,B]
  unfold actualPair rowPair twoRateWeight gram s31HighN reciprocalPoly
  simp only [mul_real,sub_real,add_real,div_real,rat_real,zero_real,one_real,two_real,A0_real,Expr.real,
    penalty_real,feature_real,FranklS31TightRowOne.sq,R]
  norm_num [pow_two]

end
end FranklS31RowSevenHotScore
#print axioms FranklS31RowSevenHotScore.scaled_row_seven_is_actual

