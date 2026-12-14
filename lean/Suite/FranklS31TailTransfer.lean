import Suite.FranklS31TailTransferCore
import Suite.FranklS31InsideFittedBandCore
import Suite.FranklS31TightRowOneSourceIdentity
import Suite.FranklS31FittedBandBranch
import Suite.FranklS31ClosedFullTailJoin
import Suite.FranklS31TailNumerics

namespace FranklS31ActualSmallTail
open Set Real
open FranklS31Directed FranklS31SevenSingleton FranklS31TailNumerics
open FranklS31InsideFittedBand (tauE etaE kE fixedE βE centerQ)
open FranklS31AllOriginalRankDebits FranklS31OriginalDebitDifference
open FranklS31FeatureGram FranklS31SmallRateTail
open FranklS31ActualFeatureSeries (rateFeature pen)
open FranklS31TightRowOne (E C sq a0 m M z energy hdelta charge feat P entropyPrice
  add_real sub_real mul_real div_real neg_real one_real two_real zero_real rat_real
  A0_real V_real feature_real penalty_real)
open FranklV22YZEarlyTangent (A0)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option pp.maxSteps 1300

def commonAST (j : Fin 7) (free : Bool) (v : E) : E :=
  let τ := tauE j
  let d := a0 (sq v)-kE j
  let shift := 2*charge/(m*τ+(.sqrt (sq (m*τ)-charge)))
  if free then
    let u := Expr.sqrt d
    2*τ*u+(Expr.meet 0 (hdelta-shift*u))/m
  else v*d/m+m*sq τ/v

def siteAST (j : Fin 7) (free : Bool) (v : E) : E :=
  -2*M*FranklS31TightRowOne.V v-P (sq v)+energy*commonAST j free v+etaE j*m/v

def constR (e : E) : ℝ := e.real (tailEnv 0)
def siteR (j : Fin 7) (free : Bool) (v : ℝ) : ℝ :=
  (siteAST j free (.coord 0)).real (tailEnv v)
def commonR (j : Fin 7) (free : Bool) (v : ℝ) : ℝ :=
  (commonAST j free (.coord 0)).real (tailEnv v)
def branchR (j : Fin 7) (v : ℝ) : ℝ :=
  (tailBranch j (.coord 0)).real (tailEnv v)
def actualSite (j : Fin 7) (v : ℝ) : ℝ :=
  if 0≤branchR j v then siteR j true v else siteR j false v

def eN : ℝ := constR (C 0.015095317)
def lR (j : Fin 7) : ℝ := (-2*M-P (sq (C (xCut j)))).real (tailEnv 0)

def formulaR (j : Fin 7) (right free : Bool) (y : ℝ) : ℝ :=
  let q : ℝ := qRat right
  let x₀ : ℝ := xCut j
  let Δ := A0 q-A0 y
  let den := A0 x₀-A0 y
  let sy := siteR j free y
  let cap := min 1 (Δ/den)
  let v := (centerQ j:ℝ)-((stripe j).ξ:ℝ)*eN/2
  let d := max 0 (max ((1-cap)*rateFeature y-v) (v-rateFeature y))
  constR z*(constR (fixedE j)+constR βE*A0 q+sy+
    Δ*(constR (etaE j*m)/(x₀*(1-log x₀))-max (sy-lR j) 0/den)+d^2/eN-((stripe j).ξ:ℝ)^2*eN/4)

theorem siteR_exact (j : Fin 7) (free : Bool) (v : ℝ) :
    siteR j free v = -2*constR M*FranklS31ActualFeatureSeries.V v-pen (v*v)+
      constR energy*commonR j free v+constR (etaE j*m)/v := by
  unfold siteR siteAST
  simp only [add_real,sub_real,mul_real,div_real,neg_real,two_real,Expr.real,tailEnv,V_real,
    penalty_real,FranklS31TightRowOne.sq]
  simp only [zero_real,zero_sub,constR,commonR,mul_real] <;> rfl

theorem commonR_exact (j : Fin 7) (free : Bool) (v : ℝ) :
    let τ := constR (tauE j)
    let d := A0 (v*v)-constR (kE j)
    let shift := 2*constR charge/(constR m*τ+sqrt ((constR m*τ)^2-constR charge))
    commonR j free v = if free then 2*τ*sqrt d+min 0 (constR hdelta-shift*sqrt d)/constR m
      else v*d/constR m+constR m*τ^2/v := by
  cases free <;> simp only [commonR,commonAST,if_pos rfl,if_neg Bool.false_ne_true,if_true,
    FranklS31TightRowOne.sq,Expr.real,tailEnv,add_real,sub_real,mul_real,div_real,
    A0_real,zero_real,two_real,pow_two] <;> rfl

theorem branchR_exact (j : Fin 7) (v : ℝ) :
    branchR j v = binEntropy (v*v)-constR (kE j)*(v*v)-(constR m*constR (tauE j))^2 := by
  unfold branchR tailBranch
  simp only [FranklS31TightRowOne.sq,sub_real,mul_real,Expr.real,tailEnv,
    FranklS31FittedBandBranch.bin_entropy_AST,pow_two]
  rfl

theorem formulaR_exact (j : Fin 7) (right free : Bool) (y : ℝ) :
    (tailExpr j right free (.coord 0)).real (tailEnv y)=formulaR j right free y := by
  have ez : z.real (tailEnv y)=z.real (tailEnv 0) := rfl
  have em : m.real (tailEnv y)=m.real (tailEnv 0) := rfl
  have eM : M.real (tailEnv y)=M.real (tailEnv 0) := rfl
  have ec : FranklS31TightRowOne.constantAtSourceMean.real (tailEnv y)=
        FranklS31TightRowOne.constantAtSourceMean.real (tailEnv 0) := rfl
  have ek : FranklS31TightRowOne.k0.real (tailEnv y)=FranklS31TightRowOne.k0.real (tailEnv 0) := rfl
  have en : energy.real (tailEnv y)=energy.real (tailEnv 0) := rfl
  have ep : entropyPrice.real (tailEnv y)=entropyPrice.real (tailEnv 0) := rfl
  have ecut : (P (C (xCut j)*C (xCut j))).real (tailEnv y)=
        (P (C (xCut j)*C (xCut j))).real (tailEnv 0) := rfl
  unfold tailExpr formulaR siteR siteAST lR eN
  cases free <;>
  simp only [constR,commonAST,if_pos rfl,if_neg Bool.false_ne_true,if_true,
     FranklS31TightRowOne.sq, fixedE,βE,centerQ,FranklS31InsideFittedBand.priceE,
     tauE,etaE,kE,add_real,sub_real,mul_real,div_real,neg_real,
     zero_real,one_real,two_real,show ((4:E).real (tailEnv y))=4 by
       change ((4:ℚ):ℝ)=4
       norm_num,
     rat_real,A0_real,feature_real,Expr.real,tailEnv,ez,em,eM,ec,ek,en,ep,ecut,pow_two] <;> ring

theorem lR_exact (j : Fin 7) :
    lR j = -2*constR M-pen ((xCut j:ℝ)*(xCut j:ℝ)) := by
  unfold lR
  simp only [sub_real,mul_real,neg_real,two_real,FranklS31TightRowOne.sq,penalty_real,rat_real]
  rfl

def actualPair (j : Fin 7) (q x y : ℝ) : ℝ :=
  constR z*FranklS31TwoRateWeight.rowPair x y (constR (fixedE j))
    (constR βE) (actualSite j x) (actualSite j y) (centerQ j) (stripe j).ξ q

theorem formulaR_le_actualPair_of_site_lower (j : Fin 7) (right free : Bool) {x y : ℝ}
    (hx : x∈Ioc (0:ℝ) 1) (hy : y∈Ioc (0:ℝ) 1)
    (hx₀ : (xCut j:ℝ)∈Ioc (0:ℝ) 1)
    (hxcut : x≤(xCut j:ℝ))
    (hq : (qRat right:ℝ)∈Ioc (0:ℝ) 1)
    (horder : x≤(qRat right:ℝ) ∧ (qRat right:ℝ)≤y ∧ (xCut j:ℝ)<y)
    (hη : 0≤constR (etaE j)) (hm : 0≤constR m)
    (hxSite : lR j+constR (etaE j*m)/x≤actualSite j x)
    (hySite : siteR j free y=actualSite j y) :
    formulaR j right free y≤actualPair j (qRat right:ℝ) x y := by
  let q : ℝ := qRat right
  let x₀ : ℝ := xCut j
  let Δ := A0 q-A0 y
  let w := Δ/(A0 x-A0 y)
  let cap := min 1 (Δ/(A0 x₀-A0 y))
  let f := w*rateFeature x+(1-w)*rateFeature y
  let sy := siteR j free y
  let sx := actualSite j x
  let v := (centerQ j:ℝ)-((stripe j).ξ:ℝ)*eN/2
  let d := max 0 (max ((1-cap)*rateFeature y-v) (v-rateFeature y))
  have hgap : 0<A0 x₀-A0 y := sub_pos.mpr (A0_anti_Ioc hx₀ hy horder.2.2)
  have hax : A0 x₀≤A0 x := A0_anti_Ioc.antitoneOn hx hx₀ hxcut
  have he : 0≤Δ := sub_nonneg.mpr (A0_anti_Ioc.antitoneOn hq hy horder.2.1)
  have hfit : A0 q≤A0 x := A0_anti_Ioc.antitoneOn hx hq horder.1
  have Hη : constR (etaE j*m)=constR (etaE j)*constR m := rfl
  have hfsite : lR j+constR (etaE j)*constR m/x≤sx := by
    simpa only [←Hη] using hxSite
  have hL := small_rate_reciprocal_envelope (e:=A0 q) (sy:=sy) (L:=lR j) (sx:=sx)
    hx hx₀ hy hxcut hgap hax he hη hm hfsite
  rw [max_comm 0 (sy-lR j)] at hL
  have H := tail_feature_interval hx hy (horder.1.trans horder.2.1) hgap hax he hfit
  have nn : 0<eN := by norm_num [eN,constR,C,Expr.real]
  have poly := reciprocal_poly_interval_floor (ξ:=(stripe j).ξ) (fc:=(centerQ j:ℝ)) nn H.1 H.2
  have dn : 0<A0 x-A0 y := hgap.trans_le (sub_le_sub_right hax _)
  have g0 : 0≤w := div_nonneg he dn.le
  have g1 : w≤1 := (div_le_iff₀ dn).2 (by dsimp [Δ]; linarith only [hfit])
  have gg := FranklS31TwoRateWeight.gram_pays_actual_feature_difference hx hy
  have G : 0≤w*(1-w)*FranklS31ActualTileReduction.gram x y :=
    mul_nonneg (mul_nonneg g0 (sub_nonneg.mpr g1))
      ((div_nonneg (sq_nonneg _) (by norm_num [s31HighN])).trans gg)
  have eNN : eN=s31HighN := by norm_num [eN,constR,C,Expr.real,s31HighN]
  have mz : 0≤constR z := by
    change 0≤(constR m)*(constR m)
    exact mul_self_nonneg _
  unfold formulaR actualPair FranklS31TwoRateWeight.rowPair FranklS31TwoRateWeight.twoRateWeight
  apply mul_le_mul_of_nonneg_left _ mz
  rw [←hySite,←eNN,Hη]
  change constR (fixedE j)+constR βE*A0 q+sy+
    Δ*(constR (etaE j)*constR m/(x₀*(1-log x₀))-max (sy-lR j) 0/(A0 x₀-A0 y))+
    d^2/eN-((stripe j).ξ:ℝ)^2*eN/4 ≤ constR (fixedE j)+constR βE*A0 q+
    w*sx+(1-w)*sy+w*(1-w)*FranklS31ActualTileReduction.gram x y+
    reciprocalPoly eN ((stripe j).ξ:ℝ) (f-(centerQ j:ℝ))
  change sy+Δ*(constR (etaE j)*constR m/(x₀*(1-log x₀))-max (sy-lR j) 0/(A0 x₀-A0 y))≤
    w*sx+(1-w)*sy at hL
  change d^2/eN-((stripe j).ξ:ℝ)^2*eN/4≤
    reciprocalPoly eN ((stripe j).ξ:ℝ) (f-(centerQ j:ℝ)) at poly
  linarith only [hL,poly,G]

end
end FranklS31ActualSmallTail
#print axioms FranklS31ActualSmallTail.formulaR_le_actualPair_of_site_lower
