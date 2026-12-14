import Suite.FranklS31TightRowFourNet
import Suite.FranklS31TightRowOneSourceIdentity
import Suite.FranklS31IntervalFast
import Suite.FranklS31PairStripeEndpointOrSingleton

namespace FranklS31RowFourWide
open FranklS31Directed FranklS31TightRowFour
open FranklS31TwoRateWeight FranklS31OriginalDebitDifference
open FranklS31FeatureGram
open FranklS31ActualFeatureSeries (rateFeature)
open FranklS31ActualTileReduction (gram)
open FranklV22YZEarlyTangent (A0)
open FranklS31TightRowOne (E C sq a0 m z energy M hdelta feat P constantAtSourceMean entropyPrice
  sub_real add_real mul_real div_real rat_real zero_real one_real two_real A0_real penalty_real feature_real)
open Set

def coverAt (q : ℚ) : Nat→Box
  | 0 => Box.point q
  | 1 => ⟨0.062734,0.062754⟩
  | 2 => ⟨0.969666,0.969686⟩
  | _ => Box.point 0

def fits (q : ℚ) : Bool :=
  let S := stress.intervalFast (coverAt q)
  S.1 && decide ((0.01672:ℚ)≤S.2.lo)

theorem left_checked : fits 0.85248=true := by native_decide
theorem right_checked : fits 0.8556=true := by native_decide

def R (q x y : ℝ) : Nat→ℝ
  | 0 => q | 1 => x | 2 => y | _ => 0

def fixedBase : E :=
    (constantAtSourceMean+C (-0.27940238638))/z+
    M+C 0.87125+C 0.78112610634+energy*(k-sq tau)-eta-
    Expr.join (price (C 0.131)) (price (C 0.140))
def entropyB : E := 2*M-entropyPrice/m

theorem fixed_eval (q x y : ℝ) :
    (fixed (.coord 0)).real (R q x y) =
      fixedBase.real (R 0 x y)+entropyB.real (R 0 x y)*A0 q := by
  change (fixed (.coord 0)).real (R q x y) =
    fixedBase.real (R q x y)+entropyB.real (R q x y)*A0 q
  unfold fixed fixedBase entropyB
  simp only [sub_real,add_real,mul_real,div_real,A0_real,Expr.real,R]
  ring

noncomputable def scaled (q x y : ℝ) :=
  let e := R 0 x y
  rowPair x y (fixedBase.real e) (entropyB.real e)
    ((site (.coord 1) (commonLow (.coord 1))).real e)
    ((site (.coord 2) (commonHigh (.coord 2))).real e) 0.1355 (-0.0000043) q

theorem source_scaled (q x y : ℝ) :
    stress.real (R q x y) = z.real (fun _=>0)*scaled q x y := by
  have zE : z.real (R q x y)=z.real (fun _=>0) := rfl
  have fixedE := fixed_eval q x y
  have X : (site (.coord 1) (commonLow (.coord 1))).real (R q x y) =
      (site (.coord 1) (commonLow (.coord 1))).real (R 0 x y) := rfl
  have Y : (site (.coord 2) (commonHigh (.coord 2))).real (R q x y) =
      (site (.coord 2) (commonHigh (.coord 2))).real (R 0 x y) := rfl
  unfold stress numerator
  simp only [mul_real,sub_real,add_real,div_real] -- normalize the outside operations first
  -- The fixed and site identities restore the common original q-independent coefficients.
  simp only [fixedE,X,Y,zE]
  unfold scaled rowPair twoRateWeight gram price reciprocalPoly s31HighN
  simp only [mul_real,sub_real,add_real,div_real,rat_real,zero_real,one_real,two_real,A0_real,Expr.real,
    penalty_real,feature_real,FranklS31TightRowOne.sq,R]
  norm_num [pow_two]
  <;> ring

private theorem environment {x y : ℝ} {q : ℚ}
    (hx : x∈Set.Icc (0.062734:ℝ) 0.062754)
    (hy : y∈Set.Icc (0.969666:ℝ) 0.969686) :
    ∀ i, (coverAt q i).Holds (R q x y i) := by
  intro i
  rcases i with _|i
  · exact holds_point _
  rcases i with _|i
  · simpa [coverAt,R,Box.Holds] using hx
  rcases i with _|i
  · simpa [coverAt,R,Box.Holds] using hy
  · change (Box.point (0:ℚ)).Holds (0:ℝ)
    simpa only [Rat.cast_zero] using holds_point (0:ℚ)

theorem endpoint_floor {x y : ℝ} {q : ℚ}
    (hx : x∈Set.Icc (0.062734:ℝ) 0.062754)
    (hy : y∈Set.Icc (0.969666:ℝ) 0.969686)
    (hc : fits q=true) :
    (0.01672:ℝ)≤stress.real (R q x y) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨h1,h2⟩ := hc
  have H := intervalFast_sound stress _ _ (environment (q:=q) hx hy) h1
  have A := (Rat.cast_le (K:=ℝ)).2 h2
  norm_num at A ⊢
  exact A.trans H.1

theorem actual_row_four_wide_all_q_net {q x y : ℝ}
    (hq : q∈Set.Icc (0.85248:ℝ) 0.8556)
    (hx : x∈Set.Icc (0.062734:ℝ) 0.062754)
    (hy : y∈Set.Icc (0.969666:ℝ) 0.969686) :
    -(0.007:ℝ)≤stress.real (R q x y)-exactDebit 0.2227384 := by
  let Z := z.real (fun _=>0)
  have hz : 0<Z := by dsimp [Z]; rw [z,FranklS31TightRowOne.sq,mul_real,m,rat_real]; norm_num
  have floorAt (p : ℚ) (hp : fits p=true) :
      (0.01672:ℝ)/Z≤scaled p x y := by
    have hs := endpoint_floor hx hy hp
    rw [source_scaled] at hs
    apply (div_le_iff₀ hz).2
    simpa only [mul_comm (scaled p x y) Z] using hs
  have L : (0.01672:ℝ)/Z≤scaled 0.85248 x y := by
    simpa only [show ((0.85248:ℚ):ℝ)=0.85248 by norm_num] using floorAt _ left_checked
  have U : (0.01672:ℝ)/Z≤scaled 0.8556 x y := by
    simpa only [show ((0.8556:ℚ):ℝ)=0.8556 by norm_num] using floorAt _ right_checked
  have xI : x∈Set.Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.062734).trans_le hx.1,
    hx.2.trans (by norm_num)⟩
  have yI : y∈Set.Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.969666).trans_le hy.1,
    hy.2.trans (by norm_num)⟩
  have xy : x<y := hx.2.trans_lt ((by norm_num : (0.062754:ℝ)<0.969666).trans_le hy.1)
  have B : (0.01672:ℝ)/Z≤scaled q x y :=
    pair_q_endpoint_floor (a:=fixedBase.real (R 0 x y)) (β:=entropyB.real (R 0 x y))
      (sx:=(site (.coord 1) (commonLow (.coord 1))).real (R 0 x y))
      (sy:=(site (.coord 2) (commonHigh (.coord 2))).real (R 0 x y))
      (fc:=0.1355) (ξ:=-0.0000043) xI yI xy
      (by norm_num [Set.mem_Ioc]) (by norm_num [Set.mem_Ioc]) hq L U
  have H : (0.01672:ℝ)≤stress.real (R q x y) := by
    rw [source_scaled,mul_comm]
    exact (div_le_iff₀ hz).1 B
  linarith only [H,actual_row_four_debit_upper]

end FranklS31RowFourWide
#print axioms FranklS31RowFourWide.source_scaled
#print axioms FranklS31RowFourWide.endpoint_floor
#print axioms FranklS31RowFourWide.actual_row_four_wide_all_q_net
