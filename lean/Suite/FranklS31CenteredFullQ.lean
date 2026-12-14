import Suite.FranklS31CenteredBoxInterp
import Suite.FranklS31CenteredRectangle
import Suite.FranklS31PairStripeEndpointOrSingleton
import Suite.FranklS31CenteredBoxFinal

namespace FranklS31CenteredFullQ
open FranklS31Directed FranklS31CenteredBox FranklS31CenteredDerivative
open FranklS31TightRowOne (E C a0 stress fixed)

def region : Nat→Box
  | 0 => Box.point 0.85248
  | i+1 => FranklS31CenteredBox.region (i+1)
def center : Nat→Box
  | 0 => Box.point 0.85248
  | i+1 => FranklS31CenteredBox.center (i+1)

def centered_check : Bool :=
  let mid := stress.intervalFast center
  let dx := DX.intervalFast region
  let dy := DY.intervalFast region
  let gh := hingeSafe.intervalFast region
  let rp := rootPositive.intervalFast region
  let lo := lowBranch.intervalFast region
  let hi := highBranch.intervalFast region
  mid.1 && dx.1 && dy.1 && gh.1 && rp.1 && lo.1 && hi.1 &&
  decide (0<gh.2.lo ∧ 0<rp.2.lo ∧ 0<lo.2.lo ∧ 0<hi.2.lo ∧
    (0.0065:ℚ)≤mid.2.lo-
      radius*max |dx.2.lo| |dx.2.hi|-
      radius*max |dy.2.lo| |dy.2.hi|)

theorem checked : centered_check=true := by native_decide

open FranklS31Directed
open FranklS31ActualFeatureSeries (rateFeature)
open FranklS31ActualTileReduction (gram)
open FranklS31FeatureGram
open FranklV22YZEarlyTangent (A0 A0_derivative)
open Set Real

open FranklS31TightRowOne (constantAtSourceMean z M energy k sq tau eta price entropyPrice m site commonLow commonHigh sub_real add_real mul_real div_real A0_real)
def SourceEnv (q x y : ℝ) : Nat→ℝ
  | 0 => q | 1 => x | 2 => y | _ => 0
noncomputable def sourceScore (q x y : ℝ) := stress.real (SourceEnv q x y)

noncomputable def wgt (q x y : ℝ) := (A0 q-A0 y)/(A0 x-A0 y)
def fixedBase : E :=
    (constantAtSourceMean+C (-0.27940238638))/z+
    M+C 0.87125+C 0.78112610634+energy*(k-sq tau)-eta-
    Expr.join (price (C 0.094)) (price (C 0.113))
def entropyB : E := 2*M-entropyPrice/m
def firstSite : E := site (.coord 1) (commonLow (.coord 1))
def secondSite : E := site (.coord 2) (commonHigh (.coord 2))

theorem fixed_eval (q x y : ℝ) :
    (fixed (.coord 0)).real (SourceEnv q x y) =
      fixedBase.real (SourceEnv 0 x y)+entropyB.real (SourceEnv 0 x y)*A0 q := by
  change (fixed (.coord 0)).real (SourceEnv q x y) =
    fixedBase.real (SourceEnv q x y)+entropyB.real (SourceEnv q x y)*A0 q
  unfold fixed fixedBase entropyB
  simp only [sub_real,add_real,mul_real,div_real,A0_real,Expr.real,SourceEnv]
  ring


def PEnv (x y : ℝ) := SourceEnv 0.85248 x y

noncomputable def score (q : ℚ) (x y : ℝ) :=
  let F := (fixed (C q)).real (fun _=>0)
  FranklS31TightRowOne.z.real (fun _=>0)*pairScore F (FranklV22YZEarlyTangent.A0 q)
    0.015095317 0.0099923 0.1035 (realSite true) (realSite false) x y

open FranklS31Directed FranklS31CenteredDerivative
open FranklS31TightRowOne
  (E C sq a0 V P m z energy M k hdelta shiftD tau eta feat stress site commonLow commonHigh fixed
   rat_real add_real sub_real mul_real div_real neg_real zero_real one_real two_real
   A0_real V_real feature_real penalty_real M_real)
open FranklV22YZEarlyTangent (A0)
open FranklS31ActualFeatureSeries (rateFeature alpha)
open FranklS31ActualNorm (fit scale)
open FranklS31ActualTileReduction (gram)

theorem score_eval (x y : ℝ) : stress.real (PEnv x y)=score 0.85248 x y := by
  rw [FranklS31TightRowOne.stress_matches_source_components]
  have X : (site (.coord 1) (commonLow (.coord 1))).real (PEnv x y)=realSite true x :=
    site_eval (PEnv x y) true (.coord 1)
  have Y : (site (.coord 2) (commonHigh (.coord 2))).real (PEnv x y)=realSite false y :=
    site_eval (PEnv x y) false (.coord 2)
  dsimp only
  have eq : (fixed (.coord 0)).real (PEnv x y)=(fixed (C 0.85248)).real (fun _=>0) := by
    unfold fixed
    simp only [sub_real,add_real,mul_real,div_real,A0_real,Expr.real,PEnv,SourceEnv,rat_real]
    norm_num <;> rfl
  have mz : z.real (PEnv x y)=z.real (fun _=>0) := rfl
  rw [X,Y,eq,mz]
  simp only [PEnv,SourceEnv,score,pairScore,weight,FranklS31FeatureGram.s31HighN]
  norm_num
  <;> ring

open FranklS31Directed FranklS31CenteredDerivative FranklS31CenteredRectangle
open FranklS31OriginalDebitDifference
open FranklS31TightRowOne (E C sq a0 m z energy M k hdelta shiftD tau eta feat stress fixed
  sub_real mul_real A0_real)
open FranklV22YZEarlyTangent (A0 A0_derivative)
open Set Real

private def ρ₀ : ℕ→ℝ := fun _=>0
private noncomputable def qR : ℝ := 0.85248
private noncomputable def xL : ℝ := ((x₀-radius:ℚ):ℝ)
private noncomputable def xH : ℝ := ((x₀+radius:ℚ):ℝ)
private noncomputable def yL : ℝ := ((y₀-radius:ℚ):ℝ)
private noncomputable def yH : ℝ := ((y₀+radius:ℚ):ℝ)

private theorem region_env {x y : ℝ} (hx : x∈Set.Icc xL xH) (hy : y∈Set.Icc yL yH) :
    ∀ i,(region i).Holds (PEnv x y i) := by
  intro i
  rcases i with _|i
  · norm_num [region,Box.point,Box.Holds,PEnv,SourceEnv]
  rcases i with _|i
  · exact hx
  rcases i with _|i
  · exact hy
  · change (Box.point (0:ℚ)).Holds (0:ℝ)
    simpa only [Rat.cast_zero] using holds_point (0:ℚ)

private theorem center_env :
    ∀ i,(center i).Holds (PEnv (x₀:ℝ) (y₀:ℝ) i) := by
  intro i
  rcases i with _|i
  · norm_num [center,Box.point,Box.Holds,PEnv,SourceEnv]
  rcases i with _|i
  · exact holds_point _
  rcases i with _|i
  · exact holds_point _
  · change (Box.point (0:ℚ)).Holds (0:ℝ)
    simpa only [Rat.cast_zero] using holds_point (0:ℚ)

private theorem abs_le_box {u l h : ℝ} (hu : u∈Set.Icc l h) :
    |u|≤max |l| |h| := by
  refine abs_le.mpr ⟨?_,?_⟩
  · exact (neg_le_neg (le_max_left |l| |h|)).trans ((neg_abs_le l).trans hu.1)
  · exact hu.2.trans ((le_abs_self h).trans (le_max_right |l| |h|))

private theorem siteX_diff {u : ℝ} (hp : u∈Set.Ioo (0:ℝ) 1)
    (hd : siteD (k.real ρ₀) u≠0)
    (hg : 0<extraGain (k.real ρ₀) (hdelta.real ρ₀) (shiftD.real ρ₀) u) :
    HasDerivAt (realSite true) (siteDerivative true u) u := by
  have H := site_derivative (M.real ρ₀) (energy.real ρ₀) (eta.real ρ₀) (m.real ρ₀)
    (commonFreeHinge (k.real ρ₀) (tau.real ρ₀) (m.real ρ₀) (hdelta.real ρ₀) (shiftD.real ρ₀)) hp
    (commonFreeHinge_inactive_derivative (k.real ρ₀) (tau.real ρ₀) (m.real ρ₀)
      (hdelta.real ρ₀) (shiftD.real ρ₀) hp hd hg)
  exact H

private theorem siteY_diff {v : ℝ} (hp : v∈Set.Ioo (0:ℝ) 1) :
    HasDerivAt (realSite false) (siteDerivative false v) v := by
  exact site_derivative (M.real ρ₀) (energy.real ρ₀) (eta.real ρ₀) (m.real ρ₀)
    (commonConstrained (k.real ρ₀) (tau.real ρ₀) (m.real ρ₀)) hp
    (commonConstrained_derivative (k.real ρ₀) (tau.real ρ₀) (m.real ρ₀) hp)

private theorem derivative_guards {u v : ℝ} (hu : u∈Set.Icc xL xH) (hv : v∈Set.Icc yL yH) :
    u∈Set.Ioo (0:ℝ) 1 ∧ v∈Set.Ioo (0:ℝ) 1 ∧ A0 u≠A0 v := by
  have anti : StrictAntiOn A0 (Set.Ioo (0:ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact fun x hx=>(A0_derivative x hx).continuousAt.continuousWithinAt
    · intro x hx
      have H := interior_subset hx
      rw [(A0_derivative x H).deriv]
      exact div_neg_of_neg_of_pos (log_neg (sub_pos.mpr H.2) (by linarith only [H.1])) (pow_pos H.1 _)
  have uI : u∈Set.Ioo (0:ℝ) 1 := ⟨(by norm_num [xL,x₀,radius] : (0:ℝ)<xL).trans_le hu.1,
    hu.2.trans_lt (by norm_num [xH,x₀,radius])⟩
  have vI : v∈Set.Ioo (0:ℝ) 1 := ⟨(by norm_num [yL,y₀,radius] : (0:ℝ)<yL).trans_le hv.1,
    hv.2.trans_lt (by norm_num [yH,y₀,radius])⟩
  exact ⟨uI,vI,ne_of_gt (anti uI vI (hu.2.trans_lt ((by norm_num [xH,yL,x₀,y₀,radius] : xH<yL).trans_le hv.1)))⟩

/-- Uses only the actual center, two partial enclosures and branch guards.
No caller derivative or direct lower bound assumption beyond that
specific Boolean rectangle certificate. -/
theorem left_floor_conditional {x y : ℝ}
    (hx : x∈Set.Icc ((x₀-radius:ℚ):ℝ) ((x₀+radius:ℚ):ℝ))
    (hy : y∈Set.Icc ((y₀-radius:ℚ):ℝ) ((y₀+radius:ℚ):ℝ))
    (ok : centered_check=true) :
    (0.0065:ℝ)≤score 0.85248 x y := by
  let mid := stress.intervalFast center
  let dx := DX.intervalFast region
  let dy := DY.intervalFast region
  let gh := hingeSafe.intervalFast region
  let rp := rootPositive.intervalFast region
  have tests := ok
  simp only [centered_check,Bool.and_eq_true,decide_eq_true_eq] at tests
  rcases tests with ⟨⟨⟨⟨⟨⟨⟨hmid,hxok⟩,hyok⟩,hgh⟩,hrp⟩,hlo⟩,hhi⟩,
    ghpos,rppos,hlopos,hhipos,allbound⟩
  have absB (u v : ℝ) (hu : u∈Set.Icc xL xH) (hv : v∈Set.Icc yL yH) :
      HasDerivAt (fun p=>score 0.85248 p v) (DX.real (PEnv u v)) u ∧
      HasDerivAt (score 0.85248 u) (DY.real (PEnv u v)) v := by
    obtain ⟨uI,vI,hD⟩ := derivative_guards hu hv
    have RG := region_env hu hv
    have G := intervalFast_sound hingeSafe _ _ RG hgh
    have P := intervalFast_sound rootPositive _ _ RG hrp
    have GP : 0<hingeSafe.real (PEnv u v) :=
      (by exact_mod_cast ghpos : (0:ℝ)<(gh.2.lo:ℝ)).trans_le G.1
    have PP : 0<rootPositive.real (PEnv u v) :=
      (by exact_mod_cast rppos : (0:ℝ)<(rp.2.lo:ℝ)).trans_le P.1
    simp only [rootPositive,sub_real,A0_real,FranklS31TightRowOne.sq,mul_real,Expr.real,PEnv,SourceEnv,rat_real] at PP
    simp only [hingeSafe,sub_real,mul_real,sqrtE,A0_real,FranklS31TightRowOne.sq,Expr.real,PEnv,SourceEnv,rat_real] at GP
    have PP' : 0<siteD (k.real ρ₀) u := PP
    have GP' : 0<extraGain (k.real ρ₀) (hdelta.real ρ₀) (shiftD.real ρ₀) u := GP
    have hN : siteD (k.real ρ₀) u≠0 := ne_of_gt PP'
    have hs := siteX_diff uI hN GP'
    have ht := siteY_diff vI
    have X := pair_x_derivative ((fixed (C 0.85248)).real ρ₀) (A0 0.85248) 0.015095317 0.0099923 0.1035
      (realSite true) (realSite false) (siteDerivative true) uI vI hD hs
    have Y := pair_y_derivative ((fixed (C 0.85248)).real ρ₀) (A0 0.85248) 0.015095317 0.0099923 0.1035
      (realSite true) (realSite false) (siteDerivative false) uI vI hD ht
    constructor
    · rw [DX,partial_eval]
      exact X.const_mul _
    · rw [DY,partial_eval]
      exact Y.const_mul _
  have xC : (x₀:ℝ)∈Set.Icc xL xH := by norm_num [xL,xH,x₀,radius,Set.mem_Icc]
  have yC : (y₀:ℝ)∈Set.Icc yL yH := by norm_num [yL,yH,y₀,radius,Set.mem_Icc]
  obtain ⟨u,hu,v,hv,he⟩ := centered_rectangle_identity (score 0.85248)
    (fun u v=>DX.real (PEnv u v)) (fun u v=>DY.real (PEnv u v)) hx hy xC yC
    (fun u hu v hv=>(absB u v hu hv).1) (fun u hu v hv=>(absB u v hu hv).2)
  have XX := intervalFast_sound DX _ _ (region_env hu hy) hxok
  have YY := intervalFast_sound DY _ _ (region_env xC hv) hyok
  have MM := intervalFast_sound stress _ _ center_env hmid
  rw [score_eval] at MM
  have XP : |DX.real (PEnv u y)|≤((max |dx.2.lo| |dx.2.hi|:ℚ):ℝ) := by
    simpa only [Rat.cast_max,Rat.cast_abs] using abs_le_box XX
  have YP : |DY.real (PEnv x₀ v)|≤((max |dy.2.lo| |dy.2.hi|:ℚ):ℝ) := by
    simpa only [Rat.cast_max,Rat.cast_abs] using abs_le_box YY
  have xd : |x-(x₀:ℝ)|≤(radius:ℝ) := by
    push_cast at hx
    exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have yd : |y-(y₀:ℝ)|≤(radius:ℝ) := by
    push_cast at hy
    exact abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have bound (v t B : ℝ) (hv : |v|≤B) (ht : |t|≤(radius:ℝ)) :
      -((radius:ℝ)*B)≤v*t := by
    have h := mul_le_mul hv ht (abs_nonneg _) ((abs_nonneg v).trans hv)
    rw [←abs_mul,mul_comm B] at h
    exact (neg_le_neg h).trans (neg_abs_le _)
  have HH := (Rat.cast_le (K:=ℝ)).2 allbound
  push_cast at HH
  have bx := bound _ _ _ XP xd
  have by' := bound _ _ _ YP yd
  simp only [Rat.cast_max,Rat.cast_abs] at bx by'
  norm_num at HH
  rw [show (0.0065:ℝ)=13/2000 by norm_num]
  linarith only [he,HH,bx,by',MM.1]


open FranklS31TwoRateWeight
open FranklS31OriginalDebitDifference


private noncomputable def scaled (q x y : ℝ) :=
  let e := SourceEnv 0 x y
  rowPair x y (fixedBase.real e) (entropyB.real e)
    (firstSite.real e) (secondSite.real e) 0.1035 0.0099923 q

private theorem source_scaled (q x y : ℝ) :
    sourceScore q x y =
      z.real (fun _=>0)*scaled q x y := by
  unfold sourceScore scaled rowPair
  rw [FranklS31TightRowOne.stress_matches_source_components,
    fixed_eval]
  rfl

set_option maxHeartbeats 400000 in
theorem centered_rectangle_all_q_net {x y q : ℝ}
    (hx : x ∈ Set.Icc ((x₀-radius:ℚ):ℝ) ((x₀+radius:ℚ):ℝ))
    (hy : y ∈ Set.Icc ((y₀-radius:ℚ):ℝ) ((y₀+radius:ℚ):ℝ))
    (hq : q ∈ Set.Icc (0.85248:ℝ) 0.8556) :
    -(0.0018:ℝ) ≤ sourceScore q x y-exactDebit 0.1329314 := by
  let Z := z.real (fun _=>0)
  have hz : 0<Z := by dsimp [Z]; rw [z,FranklS31TightRowOne.sq,mul_real,m,rat_real]; norm_num
  have hleft : (0.0065:ℝ)≤sourceScore 0.85248 x y := by
    have E : sourceScore 0.85248 x y=score 0.85248 x y := score_eval x y
    rw [E]
    exact left_floor_conditional hx hy checked
  have hright : (0.0065:ℝ)≤sourceScore 0.8556 x y := by
    have E : sourceScore 0.8556 x y=FranklS31CenteredBox.score 0.8556 x y :=
      FranklS31CenteredBox.score_eval x y
    rw [E]
    exact centered_box_floor_conditional hx hy centered_box_checked
  have floorAt (p : ℝ) (hp : (0.0065:ℝ)≤sourceScore p x y) :
      (0.0065:ℝ)/Z≤scaled p x y := by
    rw [source_scaled] at hp
    apply (div_le_iff₀ hz).2
    simpa only [mul_comm (scaled p x y) Z] using hp
  have L := floorAt _ hleft
  have R := floorAt _ hright
  obtain ⟨xI,yI,_⟩ := derivative_guards hx hy
  have xy : x<y :=
    hx.2.trans_lt ((by norm_num [x₀,y₀,radius] :
      (((x₀+radius:ℚ):ℝ))<(((y₀-radius:ℚ):ℝ))).trans_le hy.1)
  have LM : (0.0065:ℝ)/Z≤scaled q x y :=
    pair_q_endpoint_floor (a:=(fixedBase.real (SourceEnv 0 x y)))
      (β:=(entropyB.real (SourceEnv 0 x y))) (sx:=(firstSite.real (SourceEnv 0 x y)))
      (sy:=(secondSite.real (SourceEnv 0 x y))) (fc:=0.1035) (ξ:=0.0099923)
      ⟨xI.1,xI.2.le⟩ ⟨yI.1,yI.2.le⟩ xy
      (by norm_num [Set.mem_Ioc]) (by norm_num [Set.mem_Ioc]) hq L R
  have scoreLB : (0.0065:ℝ)≤sourceScore q x y := by
    rw [source_scaled,mul_comm]
    exact (div_le_iff₀ hz).1 LM
  have D := exact_seven_debit_upper (0:Fin 7)
  have K : (FranklS31AllOriginalRankDebits.originalSeven (0:Fin 7)).κ=(0.1329314:ℚ) := by decide +kernel
  have U : (FranklS31AllOriginalRankDebits.originalSeven (0:Fin 7)).upperDebit=(0.0083:ℚ) := by decide +kernel
  rw [K,U] at D
  norm_num at D ⊢
  linarith only [scoreLB,D]

end FranklS31CenteredFullQ
#print axioms FranklS31CenteredFullQ.checked
#print axioms FranklS31CenteredFullQ.left_floor_conditional

#print axioms FranklS31CenteredFullQ.centered_rectangle_all_q_net
