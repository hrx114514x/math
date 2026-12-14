import Suite.FranklS31SevenSingletonCore
import Suite.FranklS31TightRowOneSourceIdentity
import Suite.FranklS31PairStripeEndpointOrSingleton

namespace FranklS31InsideFittedBand
open Set
open FranklS31Directed FranklS31SevenSingleton FranklS31AllOriginalRankDebits FranklS31OriginalDebitDifference
open FranklS31ActualFeatureSeries (rateFeature)
open FranklS31ActualTileReduction (gram)
open FranklS31FeatureGram
open FranklV22YZEarlyTangent (A0 A0_derivative)
open FranklS31TightRowOne (E C sq a0 V m z energy M k0 hdelta charge feat P constantAtSourceMean entropyPrice
  rat_real add_real sub_real mul_real div_real neg_real zero_real one_real two_real A0_real feature_real)

def tauE (j : Fin 7) := C (stripe j).tau
def etaE (j : Fin 7) := C (stripe j).eta
def kE (j : Fin 7) := k0-C (originalSeven j).κ
def centerQ (j : Fin 7) := ((stripe j).fl+(stripe j).fh)/2
def priceE (j : Fin 7) (v : E) : E :=
  let d := v-C (centerQ j)
  sq d/C 0.015095317+C (stripe j).ξ*d
def fixedE (j : Fin 7) : E :=
  (constantAtSourceMean+C (-0.27940238638))/z+
    M+C 0.87125+C 0.78112610634+energy*(kE j-sq (tauE j))-etaE j-
    Expr.join (priceE j (C (stripe j).fl)) (priceE j (C (stripe j).fh))
def βE : E := 2*M-entropyPrice/m
def siteE (j : Fin 7) (q : E) : E :=
  let τ := tauE j
  let η := etaE j
  let k := kE j
  let shift := 2*charge/(m*τ+(.sqrt (sq (m*τ)-charge)))
  let u := Expr.sqrt (a0 (sq q)-k)
  let common := 2*τ*u+(Expr.meet 0 (hdelta-shift*u))/m
  (-2*M*V q-P (sq q)+energy*common+η*m/q)

theorem num_eq (j : Fin 7) (q : E) (ρ : Nat→ℝ) :
    (num j q).real ρ=z.real ρ*((fixedE j).real ρ+
      βE.real ρ*A0 (q.real ρ)+(siteE j q).real ρ+
      reciprocalPoly s31HighN ((stripe j).ξ:ℝ) (rateFeature (q.real ρ)-(centerQ j:ℝ))) := by
  unfold num fixedE siteE priceE βE tauE etaE kE centerQ reciprocalPoly s31HighN
  simp only [mul_real,div_real,add_real,sub_real,A0_real,feature_real,rat_real,one_real,two_real]
  rw [show ((0.015095317:ℚ):ℝ)=(15095317/1000000000:ℝ) by norm_num]
  simp only [FranklS31TightRowOne.sq,mul_real,sub_real,feature_real,rat_real]
  ring

theorem mass_eval (ρ : Nat→ℝ) : z.real ρ=(0.6112:ℝ)^2 := by
  rw [z,FranklS31TightRowOne.sq,mul_real,m,rat_real,pow_two]
  norm_num

noncomputable def insidePair (j : Fin 7) (q x y : ℝ) :=
  let ρ := env 0
  let S := stripe j
  (0.6112:ℝ)^2*FranklS31TwoRateWeight.rowPair x y ((fixedE j).real ρ) (βE.real ρ)
    ((siteE j (.coord 0)).real (env x)) ((siteE j (.coord 0)).real (env y))
    (centerQ j) S.ξ q

theorem singleton_matches (j : Fin 7) (q : ℝ) :
    let ρ := env 0
    (expression j).real (env q)=(0.6112:ℝ)^2*
      FranklS31TwoRateWeight.rowSingleton q ((fixedE j).real ρ) (βE.real ρ)
        ((siteE j (.coord 0)).real (env q)) (centerQ j) ((stripe j).ξ:ℝ) := by
  unfold expression
  rw [num_eq,mass_eval]
  rfl

/-- Both original positive labels already lie in the fitted stripe,
and their sites use the common free/hinge formula. Entire such
two-rate square follows from the two true singleton joins. There
are no new numerical box witnesses beyond the supplied singletons. -/
theorem inside_band_pairs_from_singletons {j : Fin 7} {x y q : ℝ}
    (hx : x∈Set.Icc (0.85248:ℝ) 0.8556)
    (hy : y∈Set.Icc (0.85248:ℝ) 0.8556)
    (hq : q∈Set.Icc x y) (hxy : x<y)
    (hSingle : ∀ p∈Set.Icc (0.85248:ℝ) 0.8556,
      -((stripe j).debitAllowance:ℝ)≤(expression j).real (env p)-exactDebit ((originalSeven j).κ:ℝ)) :
    -((stripe j).debitAllowance:ℝ)≤ insidePair j q x y-exactDebit ((originalSeven j).κ:ℝ) := by
  let ρ := env 0
  let a := (fixedE j).real ρ
  let β := βE.real ρ
  let sx := (siteE j (.coord 0)).real (env x)
  let sy := (siteE j (.coord 0)).real (env y)
  let fc : ℝ := centerQ j
  let ξ : ℝ := (stripe j).ξ
  let D := exactDebit ((originalSeven j).κ:ℝ)
  let L := D-((stripe j).debitAllowance:ℝ)
  have mh : 0<(0.6112:ℝ)^2 := by norm_num
  have xI : x∈Set.Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85248).trans_le hx.1,hx.2.trans (by norm_num)⟩
  have yI : y∈Set.Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85248).trans_le hy.1,hy.2.trans (by norm_num)⟩
  have LH : L/((0.6112:ℝ)^2)≤FranklS31TwoRateWeight.rowSingleton x a β sx fc ξ := by
    have H := hSingle x hx
    rw [singleton_matches] at H
    apply (div_le_iff₀ mh).2
    change D-((stripe j).debitAllowance:ℝ)≤_
    linarith only [H]
  have RH : L/((0.6112:ℝ)^2)≤FranklS31TwoRateWeight.rowSingleton y a β sy fc ξ := by
    have H := hSingle y hy
    rw [singleton_matches] at H
    apply (div_le_iff₀ mh).2
    change D-((stripe j).debitAllowance:ℝ)≤_
    linarith only [H]
  have anti : StrictAntiOn A0 (Set.Ioo (0:ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact fun p hp=>(A0_derivative p hp).continuousAt.continuousWithinAt
    · intro p hp
      have H := interior_subset hp
      rw [(A0_derivative p H).deriv]
      apply div_neg_of_neg_of_pos _ (pow_pos H.1 _)
      exact Real.log_neg (sub_pos.mpr H.2) (by linarith only [H.1])
  have hd : A0 x≠A0 y := ne_of_gt (anti
    ⟨xI.1,hx.2.trans_lt (by norm_num)⟩ ⟨yI.1,hy.2.trans_lt (by norm_num)⟩ hxy)
  have G := FranklS31TwoRateWeight.pair_stripe_endpoint_or_singleton xI yI hxy xI yI hq hq
    (a:=a) (β:=β) (sx:=sx) (sy:=sy) (fc:=fc) (ξ:=ξ) (L:=L/((0.6112:ℝ)^2))
    (fun _=>by rw [FranklS31TwoRateWeight.rowPair_left_singleton hd]; exact LH)
    (fun _=>by simpa [FranklS31TwoRateWeight.rowPair_right_singleton] using RH)
    (fun _=>LH) (fun _=>RH)
  have F := (div_le_iff₀ mh).1 G
  change -((stripe j).debitAllowance:ℝ)≤(0.6112:ℝ)^2*
    FranklS31TwoRateWeight.rowPair x y a β sx sy fc ξ q-D
  linarith only [F]


end FranklS31InsideFittedBand
#print axioms FranklS31InsideFittedBand.inside_band_pairs_from_singletons
